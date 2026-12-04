#[path = "../runtime/ptr.rs"]
mod ptr;

use ptr::Ptr;
use std::cell::Cell;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::atomic::{AtomicUsize, Ordering};

#[derive(Clone, Debug, PartialEq, Eq)]
enum Reject {
    OffsetOverflow,
    IndexOverflow,
    BeforeAllocation,
    Bounds,
    Alignment,
    Borrow,
    Null,
    Other,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Outcome<T> {
    Value(T),
    Rejected(Reject),
}

fn panic_text(payload: Box<dyn std::any::Any + Send>) -> String {
    if let Some(text) = payload.downcast_ref::<&str>() {
        (*text).to_owned()
    } else if let Some(text) = payload.downcast_ref::<String>() {
        text.clone()
    } else {
        String::new()
    }
}

fn classify(text: &str) -> Reject {
    if text.contains("index overflow") {
        Reject::IndexOverflow
    } else if text.contains("pointer offset overflow") {
        Reject::OffsetOverflow
    } else if text.contains("before allocation start") {
        Reject::BeforeAllocation
    } else if text.contains("out of bounds") || text.contains("byte range") {
        Reject::Bounds
    } else if text.contains("unaligned") {
        Reject::Alignment
    } else if text.contains("already borrowed") {
        Reject::Borrow
    } else if text.contains("NULL ptr") {
        Reject::Null
    } else {
        Reject::Other
    }
}

fn observe<T>(f: impl FnOnce() -> T) -> Outcome<T> {
    match catch_unwind(AssertUnwindSafe(f)) {
        Ok(value) => Outcome::Value(value),
        Err(payload) => Outcome::Rejected(classify(&panic_text(payload))),
    }
}

fn panic_rhs() -> i32 {
    panic!("rhs marker")
}

#[test]
fn borrowed_positive_and_negative_loads_match() {
    let mut old_values = [10_i32, 20, 30, 40];
    let mut new_values = old_values;
    let old = Ptr::from_ref(&mut old_values).offset(2);
    let new = Ptr::from_ref(&mut new_values).offset(2);

    assert_eq!(observe(|| old.clone().offset(-1).load(0)),
               observe(|| new.load_at(-1)));
    assert_eq!(observe(|| old.clone().offset(1).load(0)),
               observe(|| new.load_at(1)));
}

#[test]
fn heap_load_and_store_match() {
    let old = Ptr::<i32>::alloc(4);
    let new = Ptr::<i32>::alloc(4);
    old.store(2, 41);
    new.store(2, 41);
    assert_eq!(observe(|| old.clone().offset(2).load(0)),
               observe(|| new.load_at(2)));

    assert_eq!(observe(|| old.clone().offset(1).store(0, 17)),
               observe(|| new.store_at_with(1, || 17)));
    assert_eq!(old.load(1), new.load(1));
}

#[test]
fn erased_load_store_and_byte_bounds_match() {
    let mut old_words = [0x0102_0304_u32, 0x1112_1314_u32];
    let mut new_words = old_words;
    let old = Ptr::from_ref(&mut old_words).cast::<u8>();
    let new = Ptr::from_ref(&mut new_words).cast::<u8>();

    assert_eq!(observe(|| old.clone().offset(7).load(0)),
               observe(|| new.load_at(7)));
    assert_eq!(observe(|| old.clone().offset(8).load(0)),
               observe(|| new.load_at(8)));
    assert_eq!(observe(|| old.clone().offset(3).store(0, 0xaa)),
               observe(|| new.store_at_with(3, || 0xaa)));
    assert_eq!(old.load(3), new.load(3));
}

#[test]
fn offset_overflow_matches_and_rhs_does_not_run() {
    let mut old_values = [1_i32];
    let mut new_values = old_values;
    let old = Ptr::from_ref(&mut old_values).offset(isize::MAX);
    let new = Ptr::from_ref(&mut new_values).offset(isize::MAX);
    let old_rhs = Cell::new(false);
    let new_rhs = Cell::new(false);

    let old_out = observe(|| {
        let derived = old.clone().offset(1);
        let value = { old_rhs.set(true); 2 };
        derived.store(0, value)
    });
    let new_out = observe(|| new.store_at_with(1, || {
        new_rhs.set(true);
        2
    }));
    assert_eq!(old_out, new_out);
    assert_eq!(old_out, Outcome::Rejected(Reject::OffsetOverflow));
    assert!(!old_rhs.get());
    assert!(!new_rhs.get());
}

#[test]
fn final_bounds_failure_happens_after_rhs() {
    let mut old_values = [1_i32];
    let mut new_values = old_values;
    let old = Ptr::from_ref(&mut old_values);
    let new = Ptr::from_ref(&mut new_values);
    let old_rhs = Cell::new(0);
    let new_rhs = Cell::new(0);

    let old_out = observe(|| {
        let derived = old.clone().offset(1);
        let value = { old_rhs.set(1); 2 };
        derived.store(0, value)
    });
    let new_out = observe(|| new.store_at_with(1, || {
        new_rhs.set(1);
        2
    }));
    assert_eq!(old_out, new_out);
    assert_eq!(old_out, Outcome::Rejected(Reject::Bounds));
    assert_eq!((old_rhs.get(), new_rhs.get()), (1, 1));
}

#[test]
fn one_past_null_and_index_overflow_match() {
    let mut old_values = [1_i32, 2];
    let mut new_values = old_values;
    let old = Ptr::from_ref(&mut old_values);
    let new = Ptr::from_ref(&mut new_values);
    assert_eq!(observe(|| old.clone().offset(2).load(0)),
               observe(|| new.load_at(2)));

    let old_null = Ptr::<i32>::null();
    let new_null = Ptr::<i32>::null();
    assert_eq!(observe(|| old_null.clone().offset(0).load(0)),
               observe(|| new_null.load_at(0)));

    assert_eq!(observe(|| old.clone().load(usize::MAX)),
               observe(|| new.load(usize::MAX)));
    assert_eq!(observe(|| old.clone().load(usize::MAX)),
               Outcome::Rejected(Reject::IndexOverflow));
}

#[test]
fn borrow_conflict_and_rhs_order_match() {
    let mut old_values = [1_i32];
    let mut new_values = old_values;
    let old = Ptr::from_ref(&mut old_values);
    let new = Ptr::from_ref(&mut new_values);
    let old_alias = old.clone();
    let new_alias = new.clone();
    let old_rhs = Cell::new(false);
    let new_rhs = Cell::new(false);

    let old_out = old.with_ref(0, |_| observe(|| {
        let derived = old_alias.clone().offset(0);
        let value = { old_rhs.set(true); 9 };
        derived.store(0, value)
    }));
    let new_out = new.with_ref(0, |_| observe(|| {
        new_alias.store_at_with(0, || {
            new_rhs.set(true);
            9
        })
    }));
    assert_eq!(old_out, new_out);
    assert_eq!(old_out, Outcome::Rejected(Reject::Borrow));
    assert!(old_rhs.get() && new_rhs.get());
}

#[test]
fn rhs_alias_write_and_rhs_panic_match() {
    let mut old_values = [1_i32, 2];
    let mut new_values = old_values;
    let old = Ptr::from_ref(&mut old_values);
    let new = Ptr::from_ref(&mut new_values);
    let old_alias = old.clone();
    let new_alias = new.clone();

    let old_out = observe(|| {
        let derived = old.clone().offset(1);
        let value = { old_alias.store(0, 7); 9 };
        derived.store(0, value)
    });
    let new_out = observe(|| new.store_at_with(1, || {
        new_alias.store(0, 7);
        9
    }));
    assert_eq!(old_out, new_out);
    assert_eq!((old.load(0), old.load(1)), (new.load(0), new.load(1)));

    let old_panicked = observe(|| -> () {
        let derived = old.clone().offset(0);
        derived.store(0, panic_rhs());
    });
    let new_panicked = observe(|| new.store_at_with(0, panic_rhs));
    assert_eq!(old_panicked, new_panicked);
    assert_eq!(old_panicked, Outcome::Rejected(Reject::Other));
}

static DROP_COUNT: AtomicUsize = AtomicUsize::new(0);

#[derive(Clone, Default)]
#[allow(dead_code)]
struct Tracked(u64);

impl Drop for Tracked {
    fn drop(&mut self) {
        DROP_COUNT.fetch_add(1, Ordering::SeqCst);
    }
}

#[test]
fn erased_heap_keepalive_survives_clone_elimination() {
    DROP_COUNT.store(0, Ordering::SeqCst);
    let owner = Ptr::<Tracked>::alloc(1);
    let erased = owner.cast::<u8>();
    let alias = erased.clone();
    drop(owner);
    assert_eq!(DROP_COUNT.load(Ordering::SeqCst), 0);
    assert_eq!(observe(|| erased.clone().offset(0).load(0)),
               observe(|| alias.load_at(0)));
    drop(erased);
    assert_eq!(DROP_COUNT.load(Ordering::SeqCst), 0);
    drop(alias);
    assert_eq!(DROP_COUNT.load(Ordering::SeqCst), 1);
}

#[test]
fn alignment_is_a_cast_time_obligation() {
    #[repr(align(4))]
    struct Aligned([u8; 8]);
    let mut storage = Aligned([0; 8]);
    let bytes = Ptr::from_ref(&mut storage.0[1..]);
    assert!(matches!(observe(|| bytes.cast::<u32>()),
                     Outcome::Rejected(Reject::Alignment)));
}

#[test]
fn non_copy_store_is_rejected_by_the_rust_type_system() {
    // `Ptr::<String>::store_at_with` cannot be called because its method has
    // `T: Copy`.  Keep a compile-time positive witness for the legacy path;
    // compiler integration tests verify that aggregate stores fall back.
    let pointer = Ptr::<String>::alloc(1);
    pointer.store(0, "legacy".to_owned());
    assert_eq!(pointer.load(0), "legacy");
}
