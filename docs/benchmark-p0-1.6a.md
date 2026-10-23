# P0-1.6A：字符串常量只读引用修复

## 工作区检查

本轮开始时，`git ls-files --deleted` 为空，已跟踪文件的 diff 只有 37 行新增、8 行删除；没有约 21,002 行的源码删除。此前的大量删除来自构建后清理的未跟踪 Menhir/ocamllex 生成文件（`rustparser/RustsurfaceParser*`、`RustsurfaceLexer.ml`）和编译日志。重新构建 `ccomp` 后这些文件会再次生成，本轮只清理这些明确的未跟踪构建产物，没有重置或覆盖已有修改。

## 原始失败分类

| benchmark | 字符串常量 `&mut` | `static mut` | union field | 其他 |
| --- | ---: | ---: | ---: | --- |
| aes | 14 | 0 | 0 | - |
| bisect | 2 | 0 | 0 | - |
| chomp | 0 | 13 | 0 | - |
| fft | 2 | 0 | 0 | - |
| knucleotide | 9 | 1 | 0 | - |
| sha1 | 2 | 1 | 4 | - |
| sha3 | 2 | 0 | 0 | - |

字符串错误来自同一条生成路径。Clight 将字符串常量保存为 `__stringlit_*` 全局数组，Rust 全局打印器正确地将其声明为不可变 `static`；但数组退化、指针实参、指针赋值和部分初始化路径无条件打印 `Ptr::from_ref(&mut __stringlit_[..])`。Rust 因此报 E0596。原始 C 中这些位置均为读取或向库函数传递字符串，例如 aes 的测试消息、bisect 的诊断文本、fft/sha1/sha3 的结果文本，以及 knucleotide 的文件名、模式和输出格式串。

`Clight2Rustlight.v` 当前把 C 指针统一映射为 `Tslice Mutable`，所以类型层没有保留字符串常量的只读来源。修复限定在打印层：识别 `__stringlit_*` place，统一使用现有的 `Ptr::from_ref_const`；普通字符数组仍使用 `Ptr::from_ref(&mut ...)`。全局指针初始化中的字符串地址采用同样规则。

`Ptr::from_ref_const` 仍返回现有的 `Ptr<T>`，而 `Ptr<T>` 本身可以调用写操作，因此这次修改消除了 Rust 对不可变静态量的可变借用，并正确覆盖现有 benchmark 的只读用法，但没有在类型层证明后续写入不可能。要明确拒绝经非 const `char *` 别名写字符串常量，需要保存只读来源或引入只读指针表示；这会触及核心翻译或 Runtime 语义，不在本轮范围内。

## 回归测试

`tests/test_string_literals.sh` 使用独立临时目录，覆盖：

- 读取一个字符串常量；
- 两个指针读取同一字符串常量；
- 可变字符数组写入并保持可变借用路径；
- const 字符串与可变数组不会混淆；
- 对 `const char *` 的写入由 C 前端明确拒绝，且不产生 Rust 文件。

前三个可执行用例同时编译 C 和生成的 Rust，并按字节比较 stdout。测试没有用对字符串常量写入这一未定义 C 行为作为等价性判据。

## 验证结果

使用当前源码重新构建 `ccomp` 成功。随后执行：

```text
opam exec --switch=rcompcerto -- make -j2 ccomp
python3 -m unittest discover -s tests -v
sh tests/test_rustlight_export.sh
sh tests/test_string_literals.sh
python3 benchmark.py --keep-failures --results /tmp/clight2rust-p016a.csv
```

15 个 Python 单元测试、独立导出测试和字符串回归测试均通过。25 项全量结果为 21 PASS、3 RUST_COMPILE_FAIL、1 RUST_RUNTIME_FAIL；CSV 与 JSON 的 benchmark/status 顺序和内容一致。

- C 编译成功 25，C 运行成功 25；
- Rustlight 翻译成功 25；
- Rust 编译成功 22；
- Rust 正常运行且 stdout/退出码均一致 21；
- 新增 PASS：aes、bisect、fft、sha3；
- chomp 仍有 13 个 `static mut` E0133；
- knucleotide 的字符串错误已消失，仍有 1 个 `static mut` E0133；
- sha1 的字符串错误已消失，仍有 1 个 `static mut` 和 4 个 union field E0133；
- vmach 仍在 `Ptr` 负偏移检查处 panic。

本轮没有新增 `unsafe`，没有修改 Runtime、核心 Coq 翻译、Split Tree、原始 benchmark 或 benchmark 判定规则。
