# Fused Access 抽象模型与 Rust Runtime 对应关系审计

审计基线：`381a7233bdf0543752e3803dd115d88094c6bdde` / `scp-fused-ablation-v1`。本轮没有修改 `runtime/ptr.rs`、`PrintRustlight.ml` 或翻译规则。新增证据是独立 Rust differential tests 和一份精简 eligibility contract；它们缩小但没有消除抽象模型与真实 Rust 语义之间的可信边界。

## 1. 总体结论

P0-3B 模型正确抓住了 fused access 的核心结构：旧/新路径采用相同 signed offset、相同 owner、相同最终 `load_from/store_from` 检查，并且 `store_at_with` 在 offset overflow check 后执行 RHS、在 RHS 后执行最终 access check。

审计同时确认四类边界：

1. Heap 与 Borrowed/Erased 的检查顺序不同，不能使用一个完全展开的统一检查序列；
2. Erased alignment 在 `cast` 时检查，access 时不重复检查；
3. clone/keepalive 对内存结果通常静默，但真实 `Rc` strong count、Drop 和 unwind 不在模型中；
4. RHS closure body 的顺序与模型一致，但 closure capture 的借用/移动发生在进入 `store_at_with`、执行 offset check 之前。这需要额外的“capture observationally silent”前置条件。

因此现有 refinement theorem 保留，但其“对应真实 Runtime”的适用条件需要收窄；不能称为 Runtime verification。

## 2. 逐函数对应表

| 真实实现 | 抽象操作 | 分类 | 证据/差异 |
|---|---|---|---|
| `PtrOwner::clone` / `Ptr::clone` | `clone_pointer` | 明确前置条件下对应 | owner class、base、offset、len 和共享 Rc 均保持；模型忽略 strong count、clone/drop 时机和 keepalive |
| `Ptr::offset` | `old_derive_pointer` | 直接一致（算术部分） | 都先做 `isize::checked_add`；成功后旧实现 clone owner，模型构造派生 record |
| `Ptr::load(idx)` | `old_direct_indexed_load`/`old_load_zero` | 明确前置条件下对应 | owner-specific index/bounds/borrow 后执行一次 `T::clone`；模型值为 `Z`，未覆盖任意有副作用 `Clone` |
| `Ptr::store(idx,val)` | `old_store_zero` | 明确前置条件下对应 | 调用时 RHS 已求值，随后 owner-specific checks/write；模型不覆盖 value Drop/invalid bit pattern |
| `Ptr::load_at(delta)` | `new_fused_derived_load` | 直接一致（控制结构） | `resolved_offset` 后调用相同 `load_from(base,0)` |
| `Ptr::store_at_with(delta,closure)` | `new_fused_derived_store` | 存在潜在差异 | body 顺序为 offset→RHS→access；closure capture 在方法进入前发生，模型未单独记录 |
| `load_from` | `check_common` + read | 明确前置条件下对应 | owner 分派、index/bounds/byte range、borrow、read；模型合并若干 RefCell 状态 |
| `store_from` | `check_common` + write | 明确前置条件下对应 | owner 分派和写路径相符；模型没有 Rust drop glue/unwind |
| `actual_index_from` | Heap access check | 直接一致（逻辑条件） | `usize→isize`、checked add、nonnegative、`actual<len` |
| `checked_erased_index_from` | Erased byte-range check | 直接一致（逻辑条件） | index conversion、checked add、nonnegative、non-ZST、checked `(actual+1)*size<=byte_len` |
| Heap owner | `Heap` | 明确前置条件下对应 | bounds→borrow_flag→allocation RefCell→read/write；模型把两个 borrow sources压缩成一个状态 |
| Borrowed owner | `Borrowed` | 依赖外部前置条件 | borrow_flag→index/bounds→raw dereference；lifetime、initialization、provenance 不在类型中 |
| Erased owner | `Erased` | 依赖更强前置条件 | borrow_flag→byte range→typed raw dereference；valid bit pattern、typed provenance 未证明 |
| keepalive | 模型 allocation liveness 假设 | 模型未覆盖 | differential test 验证一个 Heap→Erased clone/drop 场景；非一般证明 |
| `Rc<RefCell<()>> borrow_flag` | `borrow_state` | 有限对应 | shared clone/cast owner 使用同一 flag；从同一 raw address 分别构造 Ptr 时可能不共享 |
| allocation `RefCell<Box<[T]>>` | Heap memory + borrow state | 有限对应 | 仅 Heap 具有第二层 RefCell；模型没有区分其 panic 来源 |
| null | `NullOwner/InvalidOwner` | 结果类别对应 | 模型忽略 null load 的 `eprintln!`、backtrace 和完整 panic payload |
| bounds | `BoundsFailure` | 逻辑条件对应 | 模型不比较完整 panic 文本 |
| alignment | `erased_aligned` | 存在确定时序差异 | 真实 Runtime 只在 `cast<U>` 检查；模型把它当作 well-formed owner obligation，并提供 malformed-owner rejection case |
| allocation identity | `allocation_id` | 模型强于实现表示 | Heap/Rc 隐式携带 identity；Borrowed/Erased 没有显式 allocation id，依赖来源正确 |

分类含义：“直接一致”只涉及函数的纯逻辑结构，不表示 Rust raw-pointer implementation 已被 Coq 验证。

## 3. 真实执行顺序

### 3.1 Clone 和 offset

`Ptr::clone` 依 owner clone `Rc` allocation、borrow flag 和 keepalive，复制 offset/len。`Ptr::offset` 的顺序是：

1. `self.offset.checked_add(delta)`；
2. clone owner；
3. 构造临时 `Ptr`。

因此 offset overflow 发生时 owner 尚未 clone。

### 3.2 Direct indexed Oadd load

旧打印路径是 `base.clone().load(index as usize)`，fused 路径是 `base.load(index as usize)`，不是 `load_at`：

1. 求值稳定 local base；
2. 旧路径 clone receiver；
3. 求值 index 并执行 Rust `as usize` 截断转换；
4. 进入 `load`/owner dispatch；
5. `usize→isize` checked conversion；
6. owner-specific bounds/borrow/read。

P0-3B 模型已修订为 64-bit truncating conversion，negative source index 变为大 `usize`，随后以 `IndexConversionFailure` 抽象 `isize::try_from` panic。

### 3.3 Derived load

旧路径：base→delta→checked offset→owner clone→`load(0)`→owner checks→read/clone。

融合路径：base→delta→`resolved_offset`→`load_from(base,0)`→同一 owner checks→read/clone。

二者最终复用相同 `load_from` 逻辑。差异只在派生 owner clone/drop；在稳定 local base、操作期间 base 存活且 strong count 不可观察的条件下，该差异对模型 observation 静默。

### 3.4 Derived store

旧表达式的语义顺序：

1. 求值 receiver：base、delta、checked offset、owner clone、构造派生 `Ptr`；
2. 求值 index `0`；
3. 求值 RHS；
4. 进入 `store`/`store_from`；
5. owner-specific checks；
6. write；
7. 临时派生 `Ptr` drop。

融合表达式 `base.store_at_with(delta, || rhs)`：

1. 求值 base；
2. 求值 delta；
3. 构造 closure，包括捕获所需 local；
4. 进入方法，执行 `resolved_offset`；
5. 调用 closure，执行 RHS body；
6. `store_from(base,0,val)`；
7. closure/method temporaries drop。

RHS body 顺序保持，但 closure capture 位于 offset check 之前。对于 by-reference 或 primitive-Copy captures，通常没有运行时可观察副作用；如果 closure 推断为 by-value capture 非 Copy/有 Drop 对象，panic/unwind 下的 drop timing 可能变化。当前打印器限制 target type 为 primitive scalar，却没有独立证明所有捕获 observationally silent。因此真实对应需要额外前置条件：closure construction 不改变 Runtime state、不 panic、且捕获移动/Drop 时机对所选观察不可见。

## 4. Owner-specific access 顺序

### Heap load/store

1. owner dispatch；
2. `actual_index_from`：index conversion、checked add、nonnegative、len bounds；
3. `borrow_flag.borrow[_mut]()`；
4. `allocation.borrow[_mut]()`；
5. clone/read 或 assignment/write。

### Borrowed load/store

1. owner dispatch；
2. `borrow_flag.borrow[_mut]()`；
3. index conversion和 checked add；
4. nonnegative、len bounds；
5. unsafe raw read/clone 或 `ptr::write`。

### Erased load/store

1. owner dispatch；
2. `borrow_flag.borrow[_mut]()`；
3. `checked_erased_index_from`：index conversion、checked add、nonnegative、nonzero element size、checked byte end、byte-range；
4. unsafe casted raw read/clone 或 `ptr::write`。

alignment 不在上述 access 序列中；它应由先前 `cast<U>` 建立。P0-3B 模型在 correspondence 解释下只适用于 `erased_aligned=true` 的 well-formed Erased owner。

## 5. Runtime invariant 与责任归属

| Invariant | Runtime 主动检查 | Rust 类型系统 | 编译器保证 | 调用者/环境 | 当前状态 |
|---|---|---|---|---|---|
| owner 指向同一 allocation | Heap/Rc 保持；clone/cast复制 owner | `Rc` 保持对象存活 | stable local/无 representation change | raw constructor 来源正确 | Borrowed/Erased 无显式 identity proof |
| offset 以目标元素为单位 | `offset` checked add；cast换算单位 | `isize` 类型 | printer按 pointer element delta 生成 | source type信息正确 | 有代码证据，无形式证明 |
| element len/byte len一致 | bounds/byte checks；cast向下取整 | — | 不扩大已知范围 | raw len必须真实 | `usize::MAX` unknown range仍是 obligation |
| Heap 两层 borrow 状态协调 | clone/cast共享 flag和allocation Rc | `RefCell` 动态拒绝 | 不绕过 API | 无外部直接内部 Rc | 模型合并两层状态 |
| Borrowed 存活 | 无 lifetime field检查 | 构造调用期间的引用受约束，但返回 Ptr不携带 lifetime | 不应逃逸 | 调用者保证 | 未证明，重要 obligation |
| Erased layout/alignment | cast检查 size/offset/alignment | — | cast-tainted fused fallback | raw内容有效 | alignment有检查；valid bit pattern未证明 |
| 初始化/有效位模式 | 无一般检查 | typed safe source有帮助 | 支持子集应只构造合法 view | raw/FFI调用者保证 | 未证明 |
| 无活动冲突引用 | shared borrow flag/Heap RefCell | native引用受借用检查 | 不混用 native/Runtime allocation | 独立 raw Ptr需共享 flag | 部分动态保证 |
| keepalive足够 | Heap→Erased保存 `Rc<dyn Any>` | Rc ownership | 不丢失 owner | Borrowed无keepalive | Heap路径测试覆盖；Borrowed依赖外部 |
| 无 provenance 恢复需求 | 无恢复机制 | — | fused禁止 pointer cast/复杂base；vmach不支持 | 源程序避免整数往返 | 已知限制 |
| closure capture静默 | 无检查 | borrow checker防止部分非法引用 | 当前只有 target Copy限制 | 生成表达式捕获必须适合 | 新发现的 proof obligation |

## 6. Differential tests

新增：

- `tests/runtime_fused_correspondence.rs`；
- `tests/test_runtime_fused_correspondence.sh`。

测试直接在独立 allocation 上运行 legacy 与 fused 路径，比较返回值、粗粒度拒绝类别、RHS 是否执行和已发生副作用，不比较完整 panic 文本。11 项覆盖：

1. Borrowed 正/负 offset load；
2. Heap load/store；
3. Erased load/store 和 byte bounds；
4. offset overflow 且 RHS 不执行；
5. final bounds failure 前 RHS 已执行；
6. one-past、null、index overflow；
7. borrow conflict 且 RHS 顺序保持；
8. RHS 通过 alias 修改同一 allocation；
9. RHS panic；
10. Heap→Erased keepalive 和 clone/drop lifetime；
11. alignment 是 cast-time rejection，non-Copy store由 Rust `T: Copy`/printer fallback限制。

所有测试使用安全可构造状态；没有故意解引用悬垂、未初始化或无效位模式 pointer。以下情况无法由普通测试充分证明：Borrowed 悬垂、同地址不同 borrow flag、无效 typed bit pattern、完整 panic/unwind drop ordering和并发。

## 7. Eligibility judgment

审计使用如下规范性判断：

```text
EligibleFused(expr, target_type, context) iff
  base is a stable local Runtime Ptr
  and delta is an integer constant or stable scalar local
  and pointer expression is one supported Oadd/Osub layer
  and base is not cast-tainted/native-readonly
  and the derived pointer is consumed immediately
  and no pointer value is stored, returned, or passed
  and target store type is primitive Copy
  and source integer conversion matches the legacy branch
  and closure construction is observationally silent
  and the Runtime owner invariant holds.
```

真实代码对应：

- `is_runtime_stable_local_ptr_place`：稳定 local Runtime `Tslice`，排除 NativeReadOnlySlice 参数和 `fused_cast_tainted_locals`；
- `stable_fused_delta`：整数常量或整数 local；
- `fused_pointer_parts`：只接受单层 `Oadd/Osub(Eplace stable_local,delta)`；
- `Ederef`/`Pderef` 立即消费派生表达式，不生成可逃逸 `Ptr`；
- `is_primitive_scalar_type`：store 的 primitive Copy guard；
- fallback counters：complex base、delta、cast、noncopy store。

P0-3C 在 Coq 模型中加入 `eligibility_context`、`eligible_fused_load/store` 和：

- `eligible_load_refines`；
- `eligible_store_refines`。

它们证明满足规范 predicate 时可应用已有 refinement theorem，并且 `Print Assumptions` closed。但它们没有证明 OCaml printer 实现该 predicate。特别是 closure capture 静默和完整 Runtime invariant 目前不是打印器可判定的 metadata。

## 8. 确定差异、潜在风险和 theorem 收窄

### 确定差异

- alignment check 的实际位置是 cast-time，不是 access-time；
- null load 会输出 backtrace，模型只记录 `InvalidOwner`；
- 模型以单一 borrow state表示 Heap 的 borrow flag与allocation RefCell；
- 模型有显式 allocation identity，Borrowed/Erased 实现没有等价字段；
- closure capture 发生在 offset check 之前，而模型 `EvalRHS` 只表示 closure body。

### 潜在风险

- 非 Copy/有 Drop capture 在 offset panic/unwind 时可能改变 drop order；
- `T: Clone` 的自定义 `clone()` 可有可观察副作用，虽然旧/新均调用一次；模型值域未表示；
- Borrowed owner可在 referent 生命周期后继续存在；
- `from_ref_const` 仍能进入通用写接口；
- raw/Erased typed read依赖 initialization和valid bit pattern；
- independently constructed raw Ptr可能不共享 borrow flag；
- `usize::MAX` unknown range不能证明真实边界；
- panic payload/backtrace和精确 unwind顺序未保持。

### 定理适用范围的建议表述

不需要修改 Coq theorem 本身，因为它明确是抽象模型 equality。连接真实实现时应增加：

1. 64-bit target；
2. well-formed owner invariant；
3. stable local base在调用期间存活；
4. clone/keepalive strong-count变化对 observation静默；
5. load的 `Clone` 行为在两路径相同且其 panic/副作用不依赖临时 owner count；
6. primitive Copy store target；
7. closure construction/capture observationally silent；
8. 不观察完整 panic文本、backtrace和内部 Drop顺序；
9. printer eligibility 与规范 judgment 一致。

## 9. 尚未解决的 proof obligations

1. Rust 实现 `resolved_offset/load_from/store_from` 对模型操作的 refinement；
2. owner constructors建立 well-formed invariant；
3. Borrowed lifetime与raw provenance；
4. Erased initialization、valid bit pattern和alignment保持；
5. Heap dual-RefCell状态到单一 borrow state的模拟；
6. clone/drop/keepalive observational silence；
7. closure capture静默或更保守的 compiler eligibility；
8. `T::Clone`、Drop、panic/unwind observation模型；
9. OCaml `fused_pointer_parts` 对规范 eligibility predicate 的正确性；
10. Rustlight/Clight求值到模型 trace的连接；
11. unknown range与独立 raw owner的borrow identity。

## 10. SCP 可准确使用的结论

建议表述：

> We prove, in Coq, trace-and-result equivalence between legacy and fused accesses in an abstract checked-pointer model. A function-by-function audit and differential Rust tests establish correspondence for checked offset arithmetic, owner-specific bounds/byte-range checks, dynamic borrow rejection, RHS-body ordering, and logical memory effects. The correspondence assumes well-formed Runtime owners, observationally silent owner cloning and closure capture, and does not verify Rust raw-pointer validity, lifetimes, panic payloads, or the OCaml eligibility implementation.

不能写“the Rust Runtime is verified”或“the optimizer is end-to-end semantics preserving”。当前证据已足以形成一个诚实且可复核的 Fused Access correctness subsection，但必须把上表 obligations 与测试范围一起呈现。
