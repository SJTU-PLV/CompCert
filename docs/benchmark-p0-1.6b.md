# P0-1.6B：`static mut` 与 union 字段兼容性处理

## 范围与结论

本轮只调整 Rust 打印器，为 Rust 语言要求显式 `unsafe` 的 C 全局可变对象和 union 字段访问生成局部边界。没有修改核心 Coq 翻译、Split Tree、`Ptr<T>`、callback、原始 benchmark 或 benchmark 判定规则。

最终 25 项结果为 23 PASS、2 RUST_RUNTIME_FAIL。chomp 和 knucleotide 从 Rust 编译失败变为端到端 PASS；sha1 从 Rust 编译失败变为 Rust 编译成功，但运行时由现有 `Ptr::cast` 长度语义触发边界检查；vmach 的负偏移失败保持不变。

## 原始 E0133 分类

| benchmark | C 对象/操作 | 生成 Rust | 类别 | 原始数量 |
| --- | --- | --- | --- | ---: |
| chomp | `nrow`、`ncol` 的读取和写入 | `static mut` 标量读写 | 标量读取/写入 | 12 个标量读取诊断及相应写入边界；rustc 报 13 处读取 |
| chomp | `game_tree` 的读取和写入 | `static mut Ptr<...>` | 标量（指针值）读取/写入 | 包含在上述 13 处诊断中 |
| knucleotide | `ht_prime_list[i]` | mutable static 数组 `.load(i)` | 全局数组读取 | 1 |
| sha1 | `arch_big_endian` | `static mut i32` | 标量读取/写入 | 1 个读取诊断；写入原已局部包装 |
| sha1 | 局部 union `u.b[0]` | `u.b.load(0)` | union 字段读取 | 4 |
| sha1 | 局部 union `u.i = ...` | `u.i = ...` | union 字段写入 | 原已局部包装，rustc 不报错 |

这些表达式由 `Clight2Rustlight.v` 的普通 `Evar`、`Efield` 和 `Sassign` 路径转换；具体 Rust 文本由 `PrintRustlight.ml` 的 `print_place`、`pexpr`、`print_if_condition` 和 `print_stmt` 输出。Rust 要求读取/写入 `static mut` 以及读取 union 字段位于 `unsafe` 上下文。union 字段写入本身在 Rust 中是安全操作，但现有语句检测也可能因目标 place 被统一识别而包装；这属于保守兼容边界，未扩大到函数级。

## 生成规则

新增或补全以下局部规则：

1. mutable static 标量、数组元素或结构路径的值读取，在准确识别其全局标识符后生成表达式级 `unsafe { expression }`。
2. `if` 条件中存在 mutable static 或 union 字段读取时，只包装条件表达式；循环体和分支体不随之进入同一个 unsafe 区域。
3. union 字段读取通过父 place 的 `Tvariant` 类型识别，并在读取表达式处生成局部 unsafe。
4. mutable static 写入继续使用已有的叶语句级 unsafe，不包装整个函数或文件。
5. 对 mutable static 标量取地址使用 `&raw mut GLOBAL`，再调用 `Ptr::from_raw_parts(..., 1)`；不构造 `&mut GLOBAL`。C 全局对象具有静态存储期，声明类型提供对齐，标量视图长度为 1。后续解引用仍须满足 C 程序自身的别名和数据竞争前置条件。
6. 修正 `Eref` 分类：`&integer` 是指针，不能因为 referent 是整数就把整数值转换成地址。

没有生成 `unsafe fn`，也没有给整个函数或文件套 unsafe。

## unsafe 数量

对 chomp、knucleotide、sha1 单独重新导出后，只统计生成 benchmark `.rs` 中的文本 `unsafe {`，不统计复制的 Runtime：

| benchmark | P0-1.6A 生成代码 | P0-1.6B 生成代码 | 增量 | 本轮直接解决的操作 |
| --- | ---: | ---: | ---: | --- |
| chomp | 74 | 118 | +44 | `nrow`、`ncol`、`game_tree` 的局部读写上下文 |
| knucleotide | 53 | 57 | +4 | `ht_prime_list[i]` 条件读取及相关局部上下文 |
| sha1 | 45 | 51 | +6 | `arch_big_endian` 读取和四处 `u.b` union 字段读取 |

计数包含嵌套表达式与已有语句边界，因此“增量”是生成文本块数量，不等于独立的源级内存操作数量。三个文件中的 `unsafe fn` 数均为 0。

## 回归测试

`tests/static_union/` 和 `tests/test_static_union.sh` 覆盖：

- mutable static 标量读写；
- mutable static 数组读取和写入；
- mutable static 标量取地址并经 `Ptr<T>` 写入；
- 已初始化 union 的合法字段写入和读取；
- 生成代码不声明 `unsafe fn`；
- C/Rust stdout 按字节一致且退出码一致。

同时通过原有 15 个 benchmark 框架单元测试、独立 `-drustlight` 导出测试和字符串常量回归测试。

## 全量结果

执行：

```text
opam exec --switch=rcompcerto -- make -j2 ccomp
python3 -m unittest discover -s tests -v
sh tests/test_rustlight_export.sh
sh tests/test_string_literals.sh
sh tests/test_static_union.sh
python3 benchmark.py --keep-failures --results /tmp/clight2rust-p016b.csv
git diff --check
```

阶段统计：C 编译 25/25，C 运行 25/25，翻译 25/25，Rust 编译 25/25，Rust 正常运行且严格匹配 23/25。

sha1 的 union endian 探测能够编译并正确选择分支，随后在 `SHA1_copy_and_swap` 中失败：C 的 `uint32_t[2]` 经指针转换作为字节序列访问，而当前 `Ptr::cast::<u8>()` 仍保留元素数 2，访问字节索引 3 时触发 `pointer index out of bounds`。本轮没有修改 `Ptr<T>` 或关闭检查。

vmach 仍因指针负偏移触发 Runtime 检查，与本轮结果一致。

## 安全性限制与论文表述

生成代码现在包含显式、局部的 unsafe，因此不能把完整输出描述为完全 Safe Rust。论文应说明：主体翻译以安全抽象为目标；C mutable global、union 字段读取和 FFI 等兼容性边界可能生成受限 unsafe，并需要后续审计。

这些 unsafe 依赖以下前置条件：程序对 mutable static 的访问不存在并发数据竞争；union 读取的字段具有已初始化且对该字段类型有效的位模式；raw address 在全局对象生命周期内有效、对齐正确，并且后续 `Ptr` 使用遵守 C 源程序的有效范围和别名约束。本轮测试是行为回归证据，不构成这些条件的形式化证明。
