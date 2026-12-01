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
fn scoped_mutation_matches_store_for_borrowed_owner() {
    let mut values = [1_i32, 2, 3];
    let pointer = Ptr::from_ref(&mut values[..]).offset(1);
    pointer.with_mut(0, |value| *value += 7);
    assert_eq!(pointer.load(0), 9);
    assert_eq!(values, [1, 9, 3]);
}

#[test]
fn scoped_mutation_preserves_erased_bounds_and_alignment() {
    let mut values = [0x0102_0304_u32, 7_u32];
    let bytes = Ptr::from_ref(&mut values[..]).cast::<u8>();
    let words = bytes.cast::<u32>();
    words.with_mut(1, |value| *value = 11);
    assert_eq!(words.load(1), 11);
    assert!(catch_unwind(AssertUnwindSafe(|| {
        words.with_mut(2, |_| {});
    }))
    .is_err());
}

#[test]
fn scoped_mutation_uses_shared_dynamic_borrow_state() {
    let mut values = [4_i32];
    let pointer = Ptr::from_ref(&mut values[..]);
    let alias = pointer.clone();
    assert!(catch_unwind(AssertUnwindSafe(|| {
        pointer.with_mut(0, |_| {
            let _ = alias.load(0);
        });
    }))
    .is_err());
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

#[test]
fn fused_borrowed_load_store_support_positive_and_negative_offsets() {
    let mut values = [10_i32, 20, 30, 40];
    let middle = Ptr::from_ref(&mut values[..]).offset(2);
    assert_eq!(middle.load_at(-1), 20);
    middle.store_at_with(1, || 99);
    assert_eq!(values, [10, 20, 30, 99]);
}

#[test]
fn fused_heap_access_preserves_owner_and_bounds() {
    let pointer = Ptr::<i32>::alloc(3);
    pointer.store_at_with(2, || 7);
    assert_eq!(pointer.load_at(2), 7);
    assert!(catch_unwind(AssertUnwindSafe(|| pointer.load_at(3))).is_err());
}

#[test]
fn fused_erased_access_preserves_byte_bounds() {
    let mut words = [0x0102_0304_u32, 0x1112_1314_u32];
    let bytes = Ptr::from_ref(&mut words[..]).cast::<u8>();
    assert_eq!(bytes.load_at(7), words[1].to_ne_bytes()[3]);
    assert!(catch_unwind(AssertUnwindSafe(|| bytes.load_at(8))).is_err());
}

#[test]
fn fused_store_checks_offset_overflow_before_rhs() {
    let mut values = [1_i32];
    let pointer = Ptr::from_ref(&mut values[..]).offset(isize::MAX);
    let rhs_ran = std::cell::Cell::new(false);
    assert!(catch_unwind(AssertUnwindSafe(|| {
        pointer.store_at_with(1, || {
            rhs_ran.set(true);
            2
        });
    }))
    .is_err());
    assert!(!rhs_ran.get());
}

#[test]
fn fused_store_evaluates_rhs_before_bounds_and_borrow_checks() {
    let mut values = [1_i32];
    let pointer = Ptr::from_ref(&mut values[..]);
    let rhs_ran = std::cell::Cell::new(false);
    assert!(catch_unwind(AssertUnwindSafe(|| {
        pointer.store_at_with(1, || {
            rhs_ran.set(true);
            2
        });
    }))
    .is_err());
    assert!(rhs_ran.get());
}

#[test]
fn fused_null_and_one_past_accesses_are_rejected() {
    let null = Ptr::<i32>::null();
    assert!(catch_unwind(AssertUnwindSafe(|| null.load_at(0))).is_err());
    let mut values = [1_i32, 2];
    let pointer = Ptr::from_ref(&mut values[..]);
    let _one_past = pointer.offset(2).as_ptr();
    assert!(catch_unwind(AssertUnwindSafe(|| pointer.load_at(2))).is_err());
}

#[test]
fn fused_access_uses_shared_dynamic_borrow_state() {
    let mut values = [4_i32, 5];
    let pointer = Ptr::from_ref(&mut values[..]);
    let alias = pointer.clone();
    assert!(catch_unwind(AssertUnwindSafe(|| {
        pointer.with_mut(0, |_| {
            let _ = alias.load_at(1);
        });
    }))
    .is_err());
}

#[test]
fn fused_rhs_may_modify_an_alias_before_the_final_store() {
    let mut values = [1_i32, 2];
    let pointer = Ptr::from_ref(&mut values[..]);
    let alias = pointer.clone();
    pointer.store_at_with(1, || {
        alias.store(0, 9);
        7
    });
    assert_eq!(values, [9, 7]);
}

#[test]
fn fused_rhs_panic_does_not_perform_the_final_store() {
    let mut values = [1_i32, 2];
    let pointer = Ptr::from_ref(&mut values[..]);
    assert!(catch_unwind(AssertUnwindSafe(|| {
        pointer.store_at_with(1, || panic!("rhs panic"));
    }))
    .is_err());
    assert_eq!(values, [1, 2]);
}

#[test]
fn fused_erased_keepalive_survives_source_drop() {
    let words = Ptr::<u32>::alloc(2);
    words.store(0, 0x0102_0304);
    let bytes = words.cast::<u8>();
    drop(words);
    assert_eq!(bytes.load_at(0), 0x0102_0304_u32.to_ne_bytes()[0]);
}

#[test]
fn legacy_and_fused_paths_reject_the_same_invalid_final_offsets() {
    let mut values = [1_i32, 2];
    let pointer = Ptr::from_ref(&mut values[..]);
    for delta in [-1_isize, 2, isize::MAX] {
        let legacy = catch_unwind(AssertUnwindSafe(|| {
            pointer.clone().offset(delta).load(0)
        }));
        let fused = catch_unwind(AssertUnwindSafe(|| pointer.load_at(delta)));
        assert_eq!(legacy.is_err(), fused.is_err(), "delta={delta}");
    }
}
