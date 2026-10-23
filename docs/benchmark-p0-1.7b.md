# P0-1.7B：vmach 负偏移失败分析

## 范围与结论

本轮只分析 `vmach`，没有修改 Runtime、翻译器、打印器或原始 C benchmark。复现结果仍为 `RUST_RUNTIME_FAIL`。直接触发 panic 的指针访问位于 `wordcode_fib` 数组内部；失败原因是指针经整数保存并恢复后，生成代码用 `Ptr::from_raw_parts` 建立了一个以内部元素为新起点、范围为 `usize::MAX` 的 `Borrowed` owner，丢失了原数组的 allocation identity 和起点。随后向数组前部的合法回跳被误判为越过 allocation 起点。

这属于 **B 类：现有 `Ptr<T>` 的指针来源表示不足，需要跨整数往返保留或恢复 provenance，不能靠放宽负偏移检查局部修补**。同时，`vmach.c` 还独立包含对负有符号整数左移的未定义行为，并依赖指针与 `long` 往返的实现定义行为。因此，即使修复 Runtime 的来源跟踪，也不能把该 benchmark 描述为严格定义良好的可移植 C。

## 复现与诊断

执行命令：

```sh
python3 benchmark.py --only vmach --keep-failures \
  --results /tmp/clight2rust-vmach-analysis.csv
```

结构化结果为 `/tmp/clight2rust-vmach-analysis.json`，保留目录为：

```text
/private/tmp/benchmark-x66n1lyr/vmach-rm8c4doc
```

各阶段结果：C 编译、C 执行、Rust 导出、Rust 编译均成功；Rust 运行返回 `-6`。C 输出为：

```text
fib(30) = 1346269
tak(18, 12, 6) = 7
```

在 `/tmp` 中复制保留产物，并仅给复制出的 `ptr.rs` 添加诊断打印，然后以调试信息重新编译。工作区源文件没有加入这些诊断。完整调用链为：

```text
main
  -> wordcode_interp
     -> Ptr<u32>::load(0)
        -> Borrowed owner 的 signed >= 0 检查
           -> panic: pointer index before allocation start
```

对应位置是生成 Rust 的 `wordcode_interp` 中：

```rust
_128 = pc.clone();
pc = _128.clone().offset(1);
instr = _128.clone().load(0); // 触发 panic
```

失败时记录值如下。地址只用于说明本次进程中的相对关系，ASLR 会令绝对地址变化。

| 项目 | 值 |
|---|---:|
| `wordcode_fib` 数组起点 | `0x1029dc238` |
| `Borrowed.base` | `0x1029dc258` |
| 基址相对数组起点 | 32 字节，即 `wordcode_fib[8]` |
| owner `len` | `usize::MAX` |
| view `len` | `Some(usize::MAX)` |
| `offset` | `-5` 个 `u32` |
| `load` 的 `idx` | 0 |
| 计算所得 `signed` | -5 |
| 实际目标 | `wordcode_fib[3]` |

因此目标地址是数组起点后 12 字节，仍在 14 元素的 `wordcode_fib` 内，并不是实际对象之前的地址。

## C 与生成 Rust 的对应关系

原始解释器在 `test/c/vmach.c` 中执行：

```c
instr = *pc++;
/* WCALL1 / WCALL3 */
Push3((long)pc, extra_args, arg); /* WCALL3 使用 Push5，保存 pc 的原理相同 */
pc += Imm16s;

/* WRETURN */
pc = (unsigned int *) sp[1];
```

`wordcode_fib[7]` 的调用把取完该指令后的返回地址 `&wordcode_fib[8]` 保存到 VM 栈。生成 Rust 对保存操作使用：

```rust
sp.offset(2).store(0, pc.as_ptr() as isize as i64);
```

返回时对应生成代码是：

```rust
pc = Ptr::from_raw_parts(
    sp.load(1) as isize as *mut u32,
    usize::MAX,
);
```

该构造不再知道裸地址属于 `wordcode_fib[0..14]`，而把 `&wordcode_fib[8]` 记作 `Borrowed.base`、`offset = 0`。继续执行 `wordcode_fib[9]` 的递归调用时，字节码的有符号位移是 `3 - 9 - 1 = -7`；在取指自增造成的当前 offset 2 基础上得到 `offset = -5`，目标恰为原数组元素 3。下一轮 `load(0)` 在 `runtime/ptr.rs` 的 Borrowed 分支检查 `signed >= 0` 时失败。

初始实参数组并未丢失边界：生成的 `main` 使用 `Ptr::from_ref(&mut wordcode_fib[..]).cast::<u32>()`，owner 具有 14 元素的真实范围。来源信息是在 `pc -> long -> pc` 的往返处丢失。`cast` 没有参与这次失败，失败 owner 是 `Borrowed`，不是 `Erased`。

## C 语言语义判断

就立即失败的数组指针算术而言，从 `&wordcode_fib[8]` 移到同一数组的 `&wordcode_fib[3]` 是数组对象内部的指针运算。C17 6.5.6 的数组指针加减规则允许结果位于同一数组元素或 one-past；这里既没有形成数组前指针，也没有跨 allocation。

但程序还有两项独立问题：

1. 宏 `I(a,b,c,d)` 包含 `(c << 16)` 和 `(d << 24)`。多处实参是负 `int`，例如 `I(WCALL1_pop1, 0, 3-9-1, 0)` 和 `I(WOFFSETINT, 1, 0, -2)`。对负有符号值左移属于 C 未定义行为。Clang 在本次普通编译和 sanitizer 编译中均给出 11 个 `-Wshift-negative-value` 警告。
2. `(long)pc` 以及 `(unsigned int *)sp[1]` 依赖整数能保存并恢复指针。C17 6.3.2.3 将这类指针与整数转换的结果和可恢复条件留给实现定义；它不是可移植保证。在本机 macOS LP64 环境中 `long` 足以承载地址，实际运行成功，但这不能推广到所有目标。

执行：

```sh
clang -O1 -g -fsanitize=address,undefined test/c/vmach.c \
  -o /tmp/vmach-san
/tmp/vmach-san
```

程序输出与普通 C 运行一致，ASan/UBSan 没有运行时报告；编译器仍报告上述 11 个负值左移警告。静态初始化中的 UB 未被运行时 sanitizer 捕获并不构成无 UB 的证明。

因此应区分两个结论：当前 Rust panic 是 Runtime/生成表示无法关联整数恢复指针与原 allocation 所致；原 benchmark 整体又因负值左移而不属于严格定义良好的 C 子集。

## 为什么不做局部修复

不能把 `signed >= 0` 删除、把负 offset 截成 0，或让 `usize::MAX` 同时表示地址前后均无限可访问。这会把真正的 before-allocation 访问放行，并可能在 `load` 中形成越界 Rust 引用。

可信方案需要让指针转整数再转回指针时恢复原 allocation identity、完整字节边界和当前位置。可选设计包括：

- 在 Runtime 中维护地址区间注册表，`from_raw_parts` 查找包含该地址的已知 allocation，并构造“allocation base + current offset”；必须处理 allocation 生命周期、地址复用、重叠注册、静态对象、借用对象和线程安全。
- 将 C 指针整数化建模为带 provenance 的句柄，而不是普通 `i64`；这需要翻译器追踪相关转换，也会改变 C 整数运算兼容范围。
- 扩展 `PtrOwner`，显式记录 allocation base、总字节长度和当前地址，并确保所有 raw round-trip 路径共享 owner；单改 `from_raw_parts` 无法凭裸地址推导未知 allocation。

这些方案都会影响内存模型和其他 benchmark，至少需要新增以下回归测试：数组内部指针经整数往返后向前/向后移动、one-past 往返、不相关 allocation、真正的 before-start、释放后恢复、地址不属于已注册对象、不同元素类型及未对齐恢复。

当前不建议为 `vmach` 立即实施。原因是修复面超出局部边界换算，而且原程序另有明确 UB。SCP 的 Limitations 可说明：当前原型不保留经整数表示往返的指针 provenance；依赖实现定义指针整数转换或含有未定义整数操作的程序不属于已验证的定义良好子集。

## `Ptr<T>` 静态风险清单

以下为静态检查结果，不等同于已证明存在可利用缺陷，也未在本轮重构：

- **Erased owner 生命周期**：Heap cast 通过 `Rc<dyn Any>` 保留原始 `Rc<RefCell<Box<[T]>>>`，可保持分配及正确原类型析构；Borrowed cast 的 `keepalive` 为 `None`，没有 Rust 生命周期参数保证来源对象仍存活。
- **Heap cast 析构**：类型擦除后由 `Any` 中的原始 owner 析构，而不是按目标类型释放，避免了布局不匹配；但 `free` 只使当前 `Ptr` 变成 Null，其他 `Rc` 别名仍能访问，和 C 的全局失效语义不一致。
- **Borrowed 悬垂风险**：`from_ref`、`from_raw_parts` 返回的 `Ptr<T>` 未携带借用生命周期，调用者可让它逃逸来源对象作用域。
- **`from_ref_const` 可写性**：它把 `*const T` 转成 `*mut T`，返回类型仍公开 `store`/`with_mut`。若写入真正只读静态存储，会违反 Rust 与平台内存保护要求。
- **对齐、初始化和位模式**：`cast` 检查 allocation 基址对目标类型的对齐，并按字节换算范围；它不能证明目标位置已初始化，也不能证明字节构成目标 `T` 的有效位模式。`load` 随后创建 `&T` 并 clone，前置条件未由类型系统表达。
- **动态借用状态**：同一 Heap/Erased owner 的 clone/cast 共享 `borrow_flag`；同一 Borrowed owner 的 clone/cast 也共享。对同一裸地址分别调用 `from_raw_parts`（或分别从引用构造）会创建互不关联的 flag，无法检测这些 Ptr 之间的别名冲突。
- **`usize::MAX` 哨兵**：它只表示未知上界，却被检查逻辑当作极大上界；既不能证明真实对象足够大，也没有记录可访问前缀。本次 vmach 正是缺失前向范围/来源的例子。
- **unsafe 引用构造**：`load`、`with_ref`、`with_mut` 等从裸指针形成 `&T`/`&mut T`，需要地址有效、对齐、已初始化、位模式有效、生命周期足够且满足别名规则。当前边界检查只覆盖其中一部分。
- **整数往返 provenance**：打印器对指针转整数使用 `as_ptr() as isize`，整数转指针使用 `from_raw_parts(..., usize::MAX)`；allocation identity、owner 生命周期和共享借用状态均在后一步丢失。

## 本轮改动与验证边界

本轮实现代码改动为零，只新增本文档并在 `.gitignore` 中允许跟踪本文档。临时诊断均位于 `/tmp/vmach-debug`。最终全量 benchmark 的结果另以 `/tmp/clight2rust-p017b.csv` 和同名 JSON 记录；该结果用于确认既有 24 个 PASS 未回归。
