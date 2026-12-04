#[path = "../../runtime/ptr.rs"]
mod ptr;

use ptr::Ptr;
use std::cell::RefCell;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::rc::Rc;

struct Token(&'static str, Rc<RefCell<Vec<&'static str>>>);

impl Drop for Token {
    fn drop(&mut self) {
        self.1.borrow_mut().push(self.0);
    }
}

fn overflowing_base<'a>(slot: &'a mut [i32]) -> Ptr<i32> {
    Ptr::from_ref(slot).offset(isize::MAX)
}

fn legacy_order(log: Rc<RefCell<Vec<&'static str>>>) -> Vec<&'static str> {
    let mut slot = [0i32; 1];
    let p = overflowing_base(&mut slot);
    let _ = catch_unwind(AssertUnwindSafe(|| {
        let captured = Token("captured", log.clone());
        let guard = Token("guard", log.clone());
        let _ = &guard;
        p.clone().offset(1).store(0, {
            drop(captured);
            1
        });
    }));
    let result = log.borrow().clone();
    result
}

fn fused_order(log: Rc<RefCell<Vec<&'static str>>>) -> Vec<&'static str> {
    let mut slot = [0i32; 1];
    let p = overflowing_base(&mut slot);
    let _ = catch_unwind(AssertUnwindSafe(|| {
        let captured = Token("captured", log.clone());
        let guard = Token("guard", log.clone());
        let _ = &guard;
        p.store_at_with(1, || {
            drop(captured);
            1
        });
    }));
    let result = log.borrow().clone();
    result
}

#[test]
fn api_level_by_value_capture_changes_drop_order_on_offset_panic() {
    let legacy = legacy_order(Rc::new(RefCell::new(Vec::new())));
    let fused = fused_order(Rc::new(RefCell::new(Vec::new())));
    assert_eq!(legacy, vec!["guard", "captured"]);
    assert_eq!(fused, vec!["captured", "guard"]);
    assert_ne!(legacy, fused);
}
