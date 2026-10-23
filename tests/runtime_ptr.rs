#[path = "../runtime/ptr.rs"]
mod ptr;

use ptr::Ptr;
use std::panic::{catch_unwind, AssertUnwindSafe};

#[test]
fn two_u32_are_eight_addressable_bytes() {
    let mut words = [0x0102_0304_u32, 0x0506_0708_u32];
    let bytes = Ptr::from_ref(&mut words[..]).cast::<u8>();
    let expected = words.iter().flat_map(|word| word.to_ne_bytes()).collect::<Vec<_>>();
    assert_eq!(bytes.len(), Some(8));
    for (index, expected_byte) in expected.into_iter().enumerate() {
        assert_eq!(bytes.load(index), expected_byte);
    }
}

#[test]
fn last_byte_is_valid_and_first_byte_past_end_is_rejected() {
    let mut words = [0x1122_3344_u32, 0x5566_7788_u32];
    let bytes = Ptr::from_ref(&mut words[..]).cast::<u8>();
    assert_eq!(bytes.load(7), words[1].to_ne_bytes()[3]);
    assert!(catch_unwind(AssertUnwindSafe(|| bytes.load(8))).is_err());
}

#[test]
fn nonzero_offset_is_scaled_during_cast() {
    let mut words = [0x0102_0304_u32, 0x1112_1314_u32, 0x2122_2324_u32];
    let bytes = Ptr::from_ref(&mut words[..]).offset(1).cast::<u8>();
    assert_eq!(bytes.len(), Some(8));
    assert_eq!(bytes.load(0), words[1].to_ne_bytes()[0]);
    assert_eq!(bytes.load(7), words[2].to_ne_bytes()[3]);
    assert!(catch_unwind(AssertUnwindSafe(|| bytes.load(8))).is_err());
}

#[test]
fn byte_pointer_can_cast_back_to_larger_elements() {
    let mut words = [0x0102_0304_u32, 0x1112_1314_u32];
    let bytes = Ptr::from_ref(&mut words[..]).cast::<u8>();
    let words_again = bytes.cast::<u32>();
    assert_eq!(words_again.len(), Some(2));
    assert_eq!(words_again.load(0), words[0]);
    assert_eq!(words_again.load(1), words[1]);
}

#[test]
fn unaligned_or_unrepresentable_offset_cast_is_rejected() {
    let mut words = [0_u32; 2];
    let bytes = Ptr::from_ref(&mut words[..]).cast::<u8>().offset(1);
    assert!(catch_unwind(AssertUnwindSafe(|| bytes.cast::<u32>())).is_err());
}

#[repr(align(4))]
struct AlignedSixBytes([u8; 6]);

#[test]
fn indivisible_byte_length_is_rounded_down_without_expansion() {
    let mut storage = AlignedSixBytes([1, 2, 3, 4, 5, 6]);
    let words = Ptr::from_ref(&mut storage.0[..]).cast::<u32>();
    assert_eq!(words.len(), Some(1));
    assert!(catch_unwind(AssertUnwindSafe(|| words.load(1))).is_err());
}

#[test]
fn heap_cast_retains_allocation_and_shared_borrow_state() {
    let words = Ptr::<u32>::alloc(2);
    words.store(0, 0x0102_0304);
    let bytes = words.cast::<u8>();
    drop(words);
    assert_eq!(bytes.len(), Some(8));
    assert_eq!(bytes.load(0), 0x0102_0304_u32.to_ne_bytes()[0]);

    let words_again = bytes.cast::<u32>();
    assert!(catch_unwind(AssertUnwindSafe(|| {
        words_again.with_mut(0, |_| {
            let _ = bytes.load(0);
        });
    }))
    .is_err());
}

#[test]
fn ordinary_load_and_store_still_work() {
    let mut values = [1_i32, 2, 3];
    let pointer = Ptr::from_ref(&mut values[..]);
    pointer.store(1, 9);
    assert_eq!(pointer.load(0), 1);
    assert_eq!(pointer.load(1), 9);
    assert_eq!(pointer.offset(2).load(0), 3);
}

#[test]
fn one_past_pointer_can_be_formed_but_not_dereferenced() {
    let mut values = [1_u32, 2];
    let end = Ptr::from_ref(&mut values[..]).offset(2);
    let _raw_end = end.as_ptr();
    assert_eq!(end.len(), Some(0));
    assert!(catch_unwind(AssertUnwindSafe(|| end.load(0))).is_err());
}

#[test]
fn negative_offset_survives_same_size_cast_without_expanding_bounds() {
    let mut values = [10_i32, 20];
    let before = Ptr::from_ref(&mut values[..]).offset(-1).cast::<u32>();
    assert_eq!(before.offset(1).load(0), 10_u32);
    assert!(catch_unwind(AssertUnwindSafe(|| before.load(0))).is_err());
}
