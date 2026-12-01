#![allow(dead_code)]
use std::any::Any;
use std::cell::RefCell;
use std::convert::TryFrom;
use std::mem::{self, MaybeUninit};
use std::ptr::{self, NonNull};
use std::rc::Rc;

pub type CPtr<T> = *mut T;
pub type CConstPtr<T> = *const T;

pub enum PtrOwner<T> {
    Heap {
        allocation: Rc<RefCell<Box<[T]>>>,
        borrow_flag: Rc<RefCell<()>>,
    },
    Borrowed {
        base: NonNull<T>,
        len: usize,
        borrow_flag: Rc<RefCell<()>>,
    },
    /// A byte-addressed view produced by a cross-type cast.  `keepalive`
    /// retains a Heap allocation with its original element type so it is
    /// eventually dropped using the correct layout.
    Erased {
        base: NonNull<u8>,
        byte_len: usize,
        keepalive: Option<Rc<dyn Any>>,
        borrow_flag: Rc<RefCell<()>>,
    },
    Null,
}

pub struct Ptr<T> {
    owner: PtrOwner<T>,
    offset: isize,
    len: Option<usize>,
}

impl<T> PartialEq for Ptr<T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_ptr() == other.as_ptr()
    }
}

impl<T> Eq for Ptr<T> {}

impl<T> Clone for PtrOwner<T> {
    fn clone(&self) -> Self {
        match self {
            PtrOwner::Heap {
                allocation,
                borrow_flag,
            } => PtrOwner::Heap {
                allocation: allocation.clone(),
                borrow_flag: borrow_flag.clone(),
            },
            PtrOwner::Borrowed {
                base,
                len,
                borrow_flag,
            } => PtrOwner::Borrowed {
                base: *base,
                len: *len,
                borrow_flag: borrow_flag.clone(),
            },
            PtrOwner::Erased {
                base,
                byte_len,
                keepalive,
                borrow_flag,
            } => PtrOwner::Erased {
                base: *base,
                byte_len: *byte_len,
                keepalive: keepalive.clone(),
                borrow_flag: borrow_flag.clone(),
            },
            PtrOwner::Null => PtrOwner::Null,
        }
    }
}

impl<T> Clone for Ptr<T> {
    fn clone(&self) -> Self {
        Ptr {
            owner: self.owner.clone(),
            offset: self.offset,
            len: self.len,
        }
    }
}

pub trait ArrayPtrOps<T> {
    fn load(&self, idx: usize) -> T
    where
        T: Copy;
    fn store(&mut self, idx: usize, val: T);
}

impl<T: Copy, const N: usize> ArrayPtrOps<T> for [T; N] {
    fn load(&self, idx: usize) -> T {
        self[idx]
    }

    fn store(&mut self, idx: usize, val: T) {
        self[idx] = val;
    }
}

impl<T> Ptr<T> {
    pub const fn null() -> Self {
        Ptr {
            owner: PtrOwner::Null,
            offset: 0,
            len: Some(0),
        }
    }

    pub fn alloc(n: usize) -> Self
    where
        T: Default + Clone,
    {
        let b = vec![T::default(); n].into_boxed_slice();
        Ptr {
            owner: PtrOwner::Heap {
                allocation: Rc::new(RefCell::new(b)),
                borrow_flag: Rc::new(RefCell::new(())),
            },
            offset: 0,
            len: Some(n),
        }
    }

    pub fn from_ref(slice: &mut [T]) -> Self {
        let len = slice.len();
        let base = NonNull::new(slice.as_mut_ptr()).expect("slice pointer");
        Ptr {
            owner: PtrOwner::Borrowed {
                base,
                len,
                borrow_flag: Rc::new(RefCell::new(())),
            },
            offset: 0,
            len: Some(len),
        }
    }

    pub fn from_ref_const(slice: &[T]) -> Self {
        let len = slice.len();
        let base = unsafe { NonNull::new_unchecked(slice.as_ptr() as *mut T) };
        Ptr {
            owner: PtrOwner::Borrowed {
                base,
                len,
                borrow_flag: Rc::new(RefCell::new(())),
            },
            offset: 0,
            len: Some(len),
        }
    }

    pub fn from_mut(value: &mut T) -> Self {
        let slice = std::slice::from_mut(value);
        Self::from_ref(slice)
    }

    pub fn from_raw_parts(ptr: *mut T, len: usize) -> Self {
        match NonNull::new(ptr) {
            Some(base) => Ptr {
                owner: PtrOwner::Borrowed {
                    base,
                    len,
                    borrow_flag: Rc::new(RefCell::new(())),
                },
                offset: 0,
                len: Some(len),
            },
            None => Ptr::null(),
        }
    }

    pub fn from_c_ptr(ptr: CPtr<T>, len: usize) -> Self {
        Self::from_raw_parts(ptr, len)
    }

    pub fn from_c_const_ptr(ptr: CConstPtr<T>, len: usize) -> Self {
        Self::from_raw_parts(ptr as *mut T, len)
    }

    fn actual_index(&self, idx: usize) -> usize {
        self.actual_index_from(self.offset, idx)
    }

    fn actual_index_from(&self, base_offset: isize, idx: usize) -> usize {
        let idx_isize = isize::try_from(idx).expect("index overflow");
        let actual = base_offset
            .checked_add(idx_isize)
            .expect("pointer offset overflow");
        assert!(actual >= 0, "pointer index before allocation start");
        let len = self.len.expect("missing length information for bounds check");
        assert!(
            (actual as usize) < len,
            "pointer index out of bounds: idx={} actual={} len={} offset={}",
            idx,
            actual,
            len,
            base_offset
        );
        actual as usize
    }

    fn signed_index(&self, idx: usize) -> isize {
        let idx_isize = isize::try_from(idx).expect("index overflow");
        self.offset
            .checked_add(idx_isize)
            .expect("pointer offset overflow")
    }

    fn checked_erased_index(&self, idx: usize, byte_len: usize) -> isize {
        self.checked_erased_index_from(self.offset, idx, byte_len)
    }

    fn checked_erased_index_from(
        &self,
        base_offset: isize,
        idx: usize,
        byte_len: usize,
    ) -> isize {
        let idx_isize = isize::try_from(idx).expect("index overflow");
        let signed = base_offset
            .checked_add(idx_isize)
            .expect("pointer offset overflow");
        assert!(signed >= 0, "pointer index before allocation start");
        let element_size = mem::size_of::<T>();
        assert!(element_size != 0, "zero-sized pointer elements are unsupported");
        let element_end = (signed as usize)
            .checked_add(1)
            .and_then(|count| count.checked_mul(element_size))
            .expect("pointer byte range overflow");
        assert!(
            element_end <= byte_len,
            "pointer index out of bounds: idx={} actual={} byte_len={} element_size={} offset={}",
            idx,
            signed,
            byte_len,
            element_size,
            base_offset
        );
        signed
    }

    fn resolved_offset(&self, delta: isize) -> isize {
        self.offset
            .checked_add(delta)
            .expect("pointer offset overflow")
    }

    pub fn is_null(&self) -> bool {
        matches!(self.owner, PtrOwner::Null)
    }

    pub fn add(&self, k: usize) -> Self {
        self.offset(k as isize)
    }

    pub fn offset(&self, delta: isize) -> Self {
        let new_offset = self
            .offset
            .checked_add(delta)
            .expect("pointer offset overflow");
        Ptr {
            owner: self.owner.clone(),
            offset: new_offset,
            len: self.len,
        }
    }

    pub fn store(&self, idx: usize, val: T) {
        self.store_from(self.offset, idx, val)
    }

    fn store_from(&self, base_offset: isize, idx: usize, val: T) {
        match &self.owner {
            PtrOwner::Heap {
                allocation,
                borrow_flag,
            } => {
                let actual = self.actual_index_from(base_offset, idx);
                let _guard = borrow_flag.borrow_mut();
                let mut borrowed = allocation.borrow_mut();
                borrowed[actual] = val;
            }
            PtrOwner::Borrowed {
                base,
                len,
                borrow_flag,
            } => {
                let _guard = borrow_flag.borrow_mut();
                let idx_isize = isize::try_from(idx).expect("index overflow");
                let signed = base_offset
                    .checked_add(idx_isize)
                    .expect("pointer offset overflow");
                assert!(signed >= 0, "pointer index before allocation start");
                let bound_len = self.len.unwrap_or(*len);
                assert!(
                    (signed as usize) < bound_len,
                    "pointer index out of bounds: idx={} actual={} len={} offset={}",
                    idx,
                    signed,
                    bound_len,
                    base_offset
                );
                unsafe {
                    let slot = base.as_ptr().offset(signed);
                    ptr::write(slot, val);
                }
            }
            PtrOwner::Erased {
                base,
                byte_len,
                borrow_flag,
                ..
            } => {
                let _guard = borrow_flag.borrow_mut();
                let signed = self.checked_erased_index_from(base_offset, idx, *byte_len);
                unsafe { ptr::write(base.as_ptr().cast::<T>().offset(signed), val) }
            }
            PtrOwner::Null => panic!("store through NULL ptr"),
        }
    }

    /// Store through a derived pointer without cloning its owner.  The value
    /// is supplied by a closure so the checked offset arithmetic happens
    /// before RHS evaluation, while bounds and dynamic-borrow checks retain
    /// their original position after RHS evaluation.
    pub fn store_at_with(&self, delta: isize, value: impl FnOnce() -> T)
    where
        T: Copy,
    {
        let base_offset = self.resolved_offset(delta);
        let val = value();
        self.store_from(base_offset, 0, val);
    }

    pub fn load(&self, idx: usize) -> T
    where
        T: Clone,
    {
        self.load_from(self.offset, idx)
    }

    fn load_from(&self, base_offset: isize, idx: usize) -> T
    where
        T: Clone,
    {
        match &self.owner {
            PtrOwner::Heap {
                allocation,
                borrow_flag,
            } => {
                let actual = self.actual_index_from(base_offset, idx);
                let _guard = borrow_flag.borrow();
                let borrowed = allocation.borrow();
                borrowed[actual].clone()
            }
            PtrOwner::Borrowed {
                base,
                len,
                borrow_flag,
            } => {
                let _guard = borrow_flag.borrow();
                let idx_isize = isize::try_from(idx).expect("index overflow");
                let signed = base_offset
                    .checked_add(idx_isize)
                    .expect("pointer offset overflow");
                assert!(signed >= 0, "pointer index before allocation start");
                let bound_len = self.len.unwrap_or(*len);
                assert!(
                    (signed as usize) < bound_len,
                    "pointer index out of bounds: idx={} actual={} len={} offset={}",
                    idx,
                    signed,
                    bound_len,
                    base_offset
                );
                unsafe { (*base.as_ptr().offset(signed)).clone() }
            }
            PtrOwner::Erased {
                base,
                byte_len,
                borrow_flag,
                ..
            } => {
                let _guard = borrow_flag.borrow();
                let signed = self.checked_erased_index_from(base_offset, idx, *byte_len);
                unsafe { (*base.as_ptr().cast::<T>().offset(signed)).clone() }
            }
            PtrOwner::Null => {
                eprintln!(
                    "[ptr] null load @ idx={}, offset={}, len={:?}\nbacktrace:\n{:?}",
                    idx,
                    self.offset,
                    self.len,
                    std::backtrace::Backtrace::force_capture()
                );
                panic!("load through NULL ptr")
            }
        }
    }

    /// Load through a derived pointer without cloning its owner.
    pub fn load_at(&self, delta: isize) -> T
    where
        T: Clone,
    {
        let base_offset = self.resolved_offset(delta);
        self.load_from(base_offset, 0)
    }

    pub fn with_ref<R>(&self, idx: usize, f: impl FnOnce(&T) -> R) -> R {
        match &self.owner {
            PtrOwner::Heap {
                allocation,
                borrow_flag,
            } => {
                let actual = self.actual_index(idx);
                let _guard = borrow_flag.borrow();
                let borrowed = allocation.borrow();
                f(&borrowed[actual])
            }
            PtrOwner::Borrowed {
                base,
                len,
                borrow_flag,
            } => {
                let _guard = borrow_flag.borrow();
                let signed = self.signed_index(idx);
                assert!(signed >= 0, "pointer index before allocation start");
                let bound_len = self.len.unwrap_or(*len);
                assert!(
                    (signed as usize) < bound_len,
                    "pointer index out of bounds: idx={} actual={} len={} offset={}",
                    idx,
                    signed,
                    bound_len,
                    self.offset
                );
                unsafe { f(&*base.as_ptr().offset(signed)) }
            }
            PtrOwner::Erased {
                base,
                byte_len,
                borrow_flag,
                ..
            } => {
                let _guard = borrow_flag.borrow();
                let signed = self.checked_erased_index(idx, *byte_len);
                unsafe { f(&*base.as_ptr().cast::<T>().offset(signed)) }
            }
            PtrOwner::Null => {
                eprintln!(
                    "[ptr] null load @ idx={}, offset={}, len={:?}\nbacktrace:\n{:?}",
                    idx,
                    self.offset,
                    self.len,
                    std::backtrace::Backtrace::force_capture()
                );
                panic!("load through NULL ptr")
            }
        }
    }

    pub fn with_mut<R>(&self, idx: usize, f: impl FnOnce(&mut T) -> R) -> R {
        match &self.owner {
            PtrOwner::Heap {
                allocation,
                borrow_flag,
            } => {
                let actual = self.actual_index(idx);
                let _guard = borrow_flag.borrow_mut();
                let mut borrowed = allocation.borrow_mut();
                f(&mut borrowed[actual])
            }
            PtrOwner::Borrowed {
                base,
                len,
                borrow_flag,
            } => {
                let _guard = borrow_flag.borrow_mut();
                let signed = self.signed_index(idx);
                assert!(signed >= 0, "pointer index before allocation start");
                let bound_len = self.len.unwrap_or(*len);
                assert!(
                    (signed as usize) < bound_len,
                    "pointer index out of bounds: idx={} actual={} len={} offset={}",
                    idx,
                    signed,
                    bound_len,
                    self.offset
                );
                unsafe { f(&mut *base.as_ptr().offset(signed)) }
            }
            PtrOwner::Erased {
                base,
                byte_len,
                borrow_flag,
                ..
            } => {
                let _guard = borrow_flag.borrow_mut();
                let signed = self.checked_erased_index(idx, *byte_len);
                unsafe { f(&mut *base.as_ptr().cast::<T>().offset(signed)) }
            }
            PtrOwner::Null => panic!("store through NULL ptr"),
        }
    }

    pub fn free(&mut self) {
        match &self.owner {
            PtrOwner::Heap { .. } | PtrOwner::Erased { keepalive: Some(_), .. } => {
                self.owner = PtrOwner::Null;
                self.offset = 0;
                self.len = Some(0);
            }
            PtrOwner::Borrowed { .. } | PtrOwner::Erased { keepalive: None, .. } => {
                panic!("free on borrowed pointer")
            }
            PtrOwner::Null => {}
        }
    }

    pub fn as_ptr(&self) -> *const T {
        match &self.owner {
            PtrOwner::Heap { allocation, .. } => {
                let len = self.len.expect("missing length information for bounds check");
                assert!(self.offset >= 0, "negative offset raw pointer");
                assert!(
                    (self.offset as usize) <= len,
                    "pointer offset out of bounds: offset={} len={}",
                    self.offset,
                    len
                );
                let borrowed = allocation.borrow();
                unsafe { borrowed.as_ptr().add(self.offset as usize) }
            }
            PtrOwner::Borrowed { base, len, .. } => {
                let bound_len = self.len.unwrap_or(*len);
                assert!(self.offset >= 0, "negative offset raw pointer");
                assert!(
                    (self.offset as usize) <= bound_len,
                    "pointer offset out of bounds: offset={} len={}",
                    self.offset,
                    bound_len
                );
                unsafe { base.as_ptr().add(self.offset as usize) }
            }
            PtrOwner::Erased {
                base, byte_len, ..
            } => {
                let element_size = mem::size_of::<T>();
                assert!(element_size != 0, "zero-sized pointer elements are unsupported");
                assert!(self.offset >= 0, "negative offset raw pointer");
                let byte_offset = (self.offset as usize)
                    .checked_mul(element_size)
                    .expect("pointer byte offset overflow");
                assert!(
                    byte_offset <= *byte_len,
                    "pointer offset out of bounds: offset={} byte_len={} element_size={}",
                    self.offset,
                    byte_len,
                    element_size
                );
                unsafe { base.as_ptr().add(byte_offset).cast::<T>() }
            }
            PtrOwner::Null => std::ptr::null(),
        }
    }

    pub fn as_mut_ptr(&self) -> *mut T {
        self.as_ptr() as *mut T
    }

    pub fn c_ptr(&self) -> CPtr<T> {
        self.as_mut_ptr()
    }

    pub fn c_const_ptr(&self) -> CConstPtr<T> {
        self.as_ptr()
    }

    pub fn len(&self) -> Option<usize> {
        self.len.map(|total| {
            if self.offset >= 0 {
                total.saturating_sub(self.offset as usize)
            } else {
                total.saturating_add((-self.offset) as usize)
            }
        })
    }

    /// The translator uses this to implement C-style pointer casts.
    ///
    /// The allocation is retained with its original type, while bounds are
    /// converted through bytes.  A cast never rounds the byte range up.
    pub fn cast<U: 'static>(&self) -> Ptr<U>
    where
        T: 'static,
    {
        if matches!(self.owner, PtrOwner::Null) {
            return Ptr::null();
        }

        let source_size = mem::size_of::<T>();
        let target_size = mem::size_of::<U>();
        assert!(source_size != 0, "cannot cast a zero-sized pointer element");
        assert!(target_size != 0, "cannot cast to a zero-sized pointer element");

        let source_byte_offset = self
            .offset
            .checked_mul(isize::try_from(source_size).expect("source element size overflow"))
            .expect("pointer byte offset overflow");
        let target_size_isize =
            isize::try_from(target_size).expect("target element size overflow");
        assert!(
            source_byte_offset % target_size_isize == 0,
            "cast cannot represent the current byte offset in target elements"
        );

        let (base, byte_len, keepalive, borrow_flag) = match &self.owner {
            PtrOwner::Heap {
                allocation,
                borrow_flag,
            } => {
                let borrowed = allocation.borrow();
                let byte_len = borrowed
                    .len()
                    .checked_mul(source_size)
                    .expect("allocation byte length overflow");
                let base = NonNull::new(borrowed.as_ptr() as *mut u8)
                    .expect("heap allocation unexpectedly null");
                let keepalive: Rc<dyn Any> = allocation.clone();
                (base, byte_len, Some(keepalive), borrow_flag.clone())
            }
            PtrOwner::Borrowed {
                base,
                len,
                borrow_flag,
            } => {
                let byte_len = if *len == usize::MAX {
                    usize::MAX
                } else {
                    len.checked_mul(source_size)
                        .expect("borrowed byte length overflow")
                };
                (base.cast::<u8>(), byte_len, None, borrow_flag.clone())
            }
            PtrOwner::Erased {
                base,
                byte_len,
                keepalive,
                borrow_flag,
            } => (*base, *byte_len, keepalive.clone(), borrow_flag.clone()),
            PtrOwner::Null => unreachable!(),
        };

        assert!(
            (base.as_ptr() as usize) % mem::align_of::<U>() == 0,
            "unaligned pointer cast"
        );
        let target_len = if byte_len == usize::MAX {
            usize::MAX
        } else {
            byte_len / target_size
        };
        let target_offset = source_byte_offset / target_size_isize;

        Ptr {
            owner: PtrOwner::Erased {
                base,
                byte_len,
                keepalive,
                borrow_flag,
            },
            offset: target_offset,
            len: Some(target_len),
        }
    }
}

impl<T: 'static, const N: usize> Ptr<[T; N]> {
    pub fn row(&self, idx: usize) -> Ptr<T> {
        if let PtrOwner::Null = self.owner {
            return Ptr::null();
        }
        let actual = self.actual_index(idx);
        let base_ptr: *mut T = match &self.owner {
            PtrOwner::Heap { allocation, .. } => {
                let borrowed = allocation.borrow();
                let row_ptr = unsafe { borrowed.as_ptr().add(actual) as *mut [T; N] };
                let elem_ptr = unsafe { (*row_ptr).as_ptr() as *mut T };
                elem_ptr
            }
            PtrOwner::Borrowed { base, .. } => unsafe {
                let row_ptr = base.as_ptr().add(actual);
                (*row_ptr).as_ptr() as *mut T
            },
            PtrOwner::Erased { base, .. } => unsafe {
                base.as_ptr()
                    .cast::<[T; N]>()
                    .add(actual)
                    .cast::<T>()
            },
            PtrOwner::Null => std::ptr::null_mut(),
        };
        match NonNull::new(base_ptr) {
            Some(non_null) => {
                let borrow_flag = match &self.owner {
                    PtrOwner::Heap { borrow_flag, .. }
                    | PtrOwner::Borrowed { borrow_flag, .. }
                    | PtrOwner::Erased { borrow_flag, .. } => borrow_flag.clone(),
                    PtrOwner::Null => unreachable!(),
                };
                let owner = match &self.owner {
                    PtrOwner::Heap { allocation, .. } => {
                        let keepalive: Rc<dyn Any> = allocation.clone();
                        PtrOwner::Erased {
                            base: non_null.cast::<u8>(),
                            byte_len: N.checked_mul(mem::size_of::<T>())
                                .expect("row byte length overflow"),
                            keepalive: Some(keepalive),
                            borrow_flag,
                        }
                    }
                    PtrOwner::Erased { keepalive, .. } => PtrOwner::Erased {
                        base: non_null.cast::<u8>(),
                        byte_len: N.checked_mul(mem::size_of::<T>())
                            .expect("row byte length overflow"),
                        keepalive: keepalive.clone(),
                        borrow_flag,
                    },
                    PtrOwner::Borrowed { .. } => PtrOwner::Borrowed {
                        base: non_null,
                        len: N,
                        borrow_flag,
                    },
                    PtrOwner::Null => unreachable!(),
                };
                Ptr {
                    owner,
                    offset: 0,
                    len: Some(N),
                }
            }
            None => Ptr::null(),
        }
    }
}

impl<T> Default for Ptr<T> {
    fn default() -> Self {
        Ptr::null()
    }
}

pub trait ArrayPtrExt<T> {
    fn offset(&mut self, delta: isize) -> Ptr<T>;
}

impl<T, const N: usize> ArrayPtrExt<T> for [T; N] {
    fn offset(&mut self, delta: isize) -> Ptr<T> {
        Ptr::from_ref(&mut self[..]).offset(delta)
    }
}

pub trait ArrayPtrCastExt<T: 'static> {
    fn cast<U: 'static>(&self) -> Ptr<U>;
}

impl<T: 'static, const N: usize> ArrayPtrCastExt<T> for [T; N] {
    fn cast<U: 'static>(&self) -> Ptr<U> {
        Ptr::from_ref_const(&self[..]).cast::<U>()
    }
}

pub fn array_default<T: Default, const N: usize>() -> [T; N] {
    let mut data: [MaybeUninit<T>; N] =
        unsafe { MaybeUninit::uninit().assume_init() };
    let mut i = 0;
    while i < N {
        data[i] = MaybeUninit::new(T::default());
        i += 1;
    }
    unsafe { ptr::read(&data as *const _ as *const [T; N]) }
}
