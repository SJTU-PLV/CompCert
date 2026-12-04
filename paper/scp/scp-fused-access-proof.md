# Fused Checked Access 最小机器检查精化证明

## 1. 范围与结论

本证明原型位于 `proofs/fused_access/`，使用仓库匹配的 Coq 8.12.0 编译。它在一个独立、有限的 Runtime 抽象模型中证明三组旧/新路径产生相同的结果、拒绝类别和可观察阶段 trace：

1. direct-index load：`p.clone().load(index)` 与省略 receiver clone 的 `p.load(index)`；
2. derived load：`p.clone().offset(delta).load(0)` 与 `p.load_at(delta)`；
3. primitive `Copy` store：`p.clone().offset(delta).store(0,rhs)` 与 `p.store_at_with(delta, || rhs)`。

这些结论是机器检查的抽象模型 refinement，不是对 `runtime/ptr.rs` 的 Rust 语义验证，也不是 Clight→Rustlight 的语义保持定理。真实实现到模型的 correspondence 仍属于可信论证。

## 2. 文件与构建

- `proofs/fused_access/FusedAccessModel.v`：状态、操作语义和 refinement theorem；
- `proofs/fused_access/FusedAccessExamples.v`：成功、失败和求值顺序反例；
- `proofs/fused_access/FusedCaptureSemantics.v`：显式区分 closure capture 与
  body 求值，给出无约束融合反例，并在实际使用 `CaptureSilent` 前提下证明
  投影 trace/result refinement；
- `proofs/fused_access/Makefile`：编译及禁止 `Admitted`/`Axiom`/`Conjecture`/`Parameter` 的机械检查；
- `proofs/fused_access/README.md`：独立构建入口。

验证命令：

```sh
cd proofs/fused_access
opam exec --switch=rcompcerto -- make clean
opam exec --switch=rcompcerto -- make
opam exec --switch=rcompcerto -- coqchk FusedAccessModel FusedAccessExamples FusedCaptureSemantics
```

`make` 和 `coqchk` 均成功；两个模块经 kernel 检查。

## 3. 实际生成路径审计

P0-2K 后的打印器区分三类操作，不能统一解释为 `offset+load`：

### 3.1 Direct indexed load

`PrintRustlight.ml:710–740` 的 Oadd dereference 旧路径为 `base.clone().load(delta as usize)`。fused 模式只去掉 receiver clone，仍生成 `base.load(delta as usize)`。Rust 的 `as usize` 在冻结的 64-bit target 上是截断转换；随后 `actual_index_from` 中的 `isize::try_from(idx)` 才可能拒绝超大值。模型用 `rust_as_usize_bits` 和 `IndexConversionFailure` 保留该顺序。

### 3.2 Derived load

Osub 和明确的 negative derived access 生成 `load_at(-delta)`。Runtime `load_at`（`ptr.rs:411–418`）先用 `resolved_offset` 做 checked signed addition，再调用共享的 `load_from(base_offset,0)`。旧路径 `offset`（266–276）先做相同 checked addition，再构造带 cloned owner 的临时 `Ptr`，最后 `load(0)`。

### 3.3 Primitive Copy store

打印器只对 `is_primitive_scalar_type` 生成 `store_at_with`（`PrintRustlight.ml:2122–2147` 和 2210–2243）；非 Copy/聚合 store 回退旧路径。Runtime（`ptr.rs:332–343`）严格按以下顺序执行：

1. `resolved_offset(delta)`；
2. 调用 `FnOnce` 求 RHS；
3. `store_from(base_offset,0,val)` 执行 owner/bounds/borrow/byte-range 检查并写内存。

该顺序是模型 `old_derived_store`、`new_fused_derived_store` 和 `run_rhs_then_store` 的依据。

## 4. 抽象状态与不变量

`runtime_state` 包含：

- `allocation_id`；
- element count `allocation_len`；
- `element_size`；
- 逻辑内存 `list Z`；
- `BorrowFree | SharedBorrow | MutableBorrow`；
- Erased owner 的 `erased_byte_len` 与 cast-time alignment predicate。

`pointer` 包含 `Heap | Borrowed | Erased | NullOwner`、allocation identity 和 signed element offset。

`state_invariant` 要求：

- element size 非零；
- 逻辑内存至少覆盖声明 allocation length；
- Erased byte range 不超过模型 allocation 的总字节范围。

拒绝原因显式区分：

- `OffsetArithmeticFailure`；
- `IndexConversionFailure`；
- `BoundsFailure`；
- `AlignmentFailure`；
- `BorrowFailure`；
- `InvalidOwner`。

trace 记录 `EvalBase`、`EvalIndex`/`EvalDelta`、`CheckOffset`、`EvalRHS`、`CheckAccess`、`ReadMemory`、`WriteMemory`。`CheckAccess` 是 owner 内部检查序列的原子摘要，不声称每一个 Rust 指令都是独立可观察事件。

## 5. 旧路径与融合路径不是同一定义

模型分别定义：

- `old_direct_indexed_load` / `new_direct_indexed_load`；
- `old_derive_pointer` / `fused_resolve_offset`；
- `old_load_zero` / `fused_load_from`；
- `old_derived_load` / `new_fused_derived_load`；
- `old_store_zero` / `fused_store_from`；
- `old_derived_store` / `new_fused_derived_store`。

旧派生路径构造新的 pointer record，融合路径只计算 base offset。两者共享的是最终 owner access predicate，这与真实 Runtime 的旧/新路径最终都调用 `load_from`/`store_from` 相对应。证明不是给两个名称赋同一函数后使用自反性；`derive_resolve_correspondence` 单独证明派生 pointer 的 owner/allocation/offset 与 fused base 对应。

## 6. 主要定理

| 定理 | 陈述摘要 | 前置条件 | 状态 |
|---|---|---|---|
| `direct_indexed_load_refinement` | direct old/new 完整 execution 相等 | 模型固定 64-bit conversion；clone observationally silent | 已证明 |
| `derive_resolve_correspondence` | 旧派生 pointer 与 fused resolved offset 对应，或同类 overflow | 无额外 premise | 已证明 |
| `derived_offset_load_refinement` | derived load 的 trace、值或拒绝原因相同 | clone/keepalive 对抽象观察静默 | 已证明 |
| `primitive_copy_store_refinement` | 对任意 RHS semantics，store trace、最终状态或拒绝相同 | stored value 属于编译器许可的 primitive Copy 范围 | 已证明 |
| `load_success_result_and_state_equal` | 成功 load 返回同值 | 上述 load model assumptions | 已证明 |
| `load_failure_reason_and_trace_equal` | 失败 load 同拒绝类别、同 trace | 同上 | 已证明 |
| `store_result_and_trace_equal` | store 成功、失败、RHS panic 均保持完整结果 | 同上 | 已证明 |
| `write_state_preserves_invariant` | 合法位置的单元写保持 allocation invariant | 原 invariant；索引在逻辑内存内 | 已证明 |
| `successful_fused_store_preserves_invariant` | 成功 fused store 保持 invariant | RHS 自身满足 `rhs_preserves_invariant` | 已证明 |
| `derived_load_heap/borrowed/erased` | 三类 enabled owner 的 derived load refinement | 各 owner 的实现对应条件 | 已证明 |
| `eligible_load_refines` / `eligible_store_refines` | 满足规范性 eligibility contract 时可应用核心 refinement | stable base、pure delta、无 cast/escape、求值顺序、Runtime invariant；store 还要求 primitive Copy | 已证明；未证明 OCaml printer 实现该 predicate |

主 refinement theorem 实际对所有 owner class 量化，包括 Null；Null 在两条路径中均以 `InvalidOwner` 拒绝。Heap、Borrowed、Erased corollary 是为了明确论文支持范围。

## 7. 求值与失败顺序

模型机器检查了以下顺序：

- offset overflow：trace 截止于 `CheckOffset`，不会出现 `EvalRHS`；
- RHS 成功：offset check 后求值 RHS，随后才做最终 access check；
- RHS panic：不执行最终 access/write；
- RHS 修改同一逻辑 allocation：修改后的状态传给最终 access；如果随后 borrow check 失败，该 RHS 状态仍保留在 rejection result 中；
- 成功 write：仅在最终 access check 后出现 `WriteMemory`。

`FusedAccessExamples.v` 还检查：合法 negative offset、signed overflow、one-past dereference、null、Erased byte-range、Erased alignment invariant、read borrow conflict、negative-to-usize conversion、RHS panic，以及旧/新负面路径一致。

非 Copy store、pointer escape、cast/multi-level derived pointer 和复杂 base 不在模型优化许可内；真实打印器对它们 fallback。模型不以 C UB 的某次执行结果建立等价性。

## 8. Runtime 到抽象模型的映射

| Rust 实现 | 模型操作 | 对应事实 | 模型忽略/假设 |
|---|---|---|---|
| `Ptr::clone` / owner clone | `clone_pointer` | owner、allocation、offset、len 不变 | Rc count、Drop timing、keepalive clone 不可观察 |
| `Ptr::offset` | `old_derive_pointer` | checked signed addition 后构造派生 pointer | Rust allocation/lifetime；panic payload |
| `resolved_offset` | `fused_resolve_offset` | 相同 checked addition，不构造 owner clone | 真实 `isize` 固定为 64-bit |
| `Ptr::load` + `load_from` | `old_direct_indexed_load` / `old_load_zero` | owner dispatch、index、bounds、borrow、read | `Clone` 的用户可观察副作用；真实 RefCell 实现细节 |
| `Ptr::load_at` | `new_fused_derived_load` | resolve 后复用 `load_from(base,0)` | Rust panic/backtrace 文本 |
| `Ptr::store` + `store_from` | `old_store_zero` | final access 后 write | value Drop、unwind、valid bit pattern |
| `Ptr::store_at_with` | `new_fused_derived_store` | offset→RHS→final access/write | closure capture layout/lifetime；Rust unwind machinery |
| `actual_index_from` | `check_common` Heap branch | index conversion、signed add、bounds | allocation `RefCell` 与 borrow flag 被合并为抽象 borrow state |
| Borrowed branch | `check_common` Borrowed branch | borrow guard先于 index/bounds，随后 raw read/write | raw pointer lifetime、initialization、alias provenance |
| `checked_erased_index_from` | `check_common` Erased branch | borrow、nonnegative index、checked byte range | typed valid bit pattern；actual raw pointer |
| cast-time alignment check | `erased_aligned` invariant | 合法 Erased owner 必须已对齐 | load/store 不会在现实中重复 alignment check；模型的 `AlignmentFailure` 是 malformed-owner 边界 |

Heap 实现还会先执行显式 bounds，再取得共享 borrow flag/`allocation.borrow()`；Borrowed/Erased 则先取得 borrow flag，再计算/验证索引。模型按 owner 区分了这两种优先次序，但把同一 `CheckAccess` 内部步骤压缩为一个 trace 事件。

## 9. Print Assumptions 与可信基础

以下命令的输出均为 `Closed under the global context`：

```coq
Print Assumptions direct_indexed_load_refinement.
Print Assumptions derived_offset_load_refinement.
Print Assumptions primitive_copy_store_refinement.
Print Assumptions successful_fused_store_preserves_invariant.
```

负面示例中的 `negative_offset_inside_allocation`、`offset_failure_prevents_rhs` 和 `rhs_runs_before_final_borrow_failure` 也均 closed。新增 `.v` 文件不含 `Admitted`、`admit`、`Axiom`、`Conjecture` 或 `Parameter`。标准库的逻辑基础仍由 Coq kernel/standard library 提供。

这里的“closed”只说明 theorem 不依赖声明的逻辑公理；模型与真实 Rust 对应关系不是 Coq premise，而是论文必须披露的外部可信假设。

## 10. 尚未形式化的细节

- Rust/LLVM 对 `Rc`、`RefCell`、raw pointer、panic、unwind 和 Drop 的真实语义；
- `store_at_with` 的 closure body 在 offset check 后运行，但 closure capture 的借用/移动发生在进入方法之前；需要 capture observationally silent 前置条件；
- clone/drop/keepalive 确实对所选 observation 静默；
- `T: Clone` load 的 `clone()` 无用户可观察副作用。当前编译器主要生成 primitive/普通结构值，但模型值统一为 `Z`；
- Borrowed/Erased pointer 的 lifetime、initialization、valid bit pattern 和 provenance；
- 两个独立 owner 是否共享正确的 borrow identity；
- cast-time alignment invariant确实在所有构造路径成立；
- null load 的 `eprintln!`/backtrace 文本；模型只观察拒绝类别；
- target 不为 64-bit 时的 `isize`/`usize`；
- OCaml printer 的结构化匹配一定只对模型许可的表达式触发；
- Clight/Rustlight 求值语义到模型 `Eval*` 事件的连接；
- C observable behavior、Rust panic 和 C undefined behavior 的关系。

因此不能写“we verified the Rust Runtime”。准确说法是：“we machine-checked a refinement theorem for an abstract model of the legacy and fused checked-access paths, under an explicit implementation correspondence and RHS-invariant contract.”

## 11. SCP 可使用的理论结论

可以表述：在所定义的 64-bit abstract checked-pointer model 中，若 owner/allocation correspondence 成立，owner clone 对所选 observation 静默，且 store 的 RHS 保持 Runtime invariant，则 direct clone elimination、derived checked load fusion 和 primitive-Copy checked store fusion保持返回值/最终内存、拒绝类别以及 offset/RHS/access/write 的可观察事件顺序。定理由 Coq 8.12 kernel 检查且无额外公理。

不能表述：真实 Rust Runtime 已验证、整个 Clight2Rust 翻译语义保持、所有 panic 文本/Drop/unwind 完全一致，或所有生成 Rust 都不存在 UB。

## 12. 后续连接路线

建议依次完成：

1. 把模型中的 owner invariant 写成 `ptr.rs` 每个构造器的明确契约；
2. 用 Rust verification 工具或精化逻辑证明 `resolved_offset`、`load_from`、`store_from` 实现模型操作；
3. 为 printer 的 fused eligibility 建立结构化 judgment，并证明生成表达式满足模型前置条件；
4. 在 Rustlight 增加 Runtime primitive 的小步语义，把 Clight statement evaluation 接到事件 trace；
5. 最后才尝试整段 Clight→Rustlight simulation。

当前原型值得保留并继续扩展，但下一步最有价值的是缩小 implementation-correspondence gap，而不是增加更多抽象 owner 或 benchmark 特例。
