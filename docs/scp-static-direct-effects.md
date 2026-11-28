# P0-2E.3：StaticDirect 调用效果分析

## 结论摘要

P0-2E.2 报告的 13 个 `UnknownCall` 并不是“函数内出现任意调用即回退”。它们都存在局部
数组地址或派生地址作为实参传递。对于只传纯标量、数组尚未通过别名逃逸的调用，原分析路径
已经能够继续检查标量表达式；本轮将该事实显式建模为 `NoAccessToAllocation`，并增加直接
内部函数参数的保守效果摘要。

重新分析后，13 个模糊的 `UnknownCall` 均改记为更准确的
`CallReceivesAllocation`。没有一个可以在“不建立 StaticDirect/Ptr 表示桥接”的约束下升级为
StaticDirect。因此 benchmark 覆盖率仍为 1/15，而不是为了提高覆盖率放宽 allocation 级
全有或全无不变量。

## 调用效果模型

分析模块定义五类效果：

- `NoAccessToAllocation`：数组地址未出现在任何 pointer-valued 实参中，且此前没有别名、
  cast、存储或返回造成的间接可达性；
- `ReadOnlyAccess`：直接内部函数的对应 pointer 参数只被保守地观察为读取；
- `MayWrite`：该参数出现在赋值左值可达路径；
- `MayEscape`：参数被返回、保存为指针值，或通过分析可见路径继续传播；
- `UnknownEffect`：外部函数、builtin、函数指针、参数继续传给未知调用、递归/复杂转发，
  或目标 allocation 已经通过别名间接可达。

实现先为每个内部函数的参数建立语法效果上界，再分析调用点。直接调用可以按实参位置查询
摘要；外部函数和间接调用从不按函数名白名单放行。摘要是保守工程分析，不是 Coq 证明：
`ReadOnlyAccess` 和 `MayWrite` 表示“当前扫描器得到的上界”，不能单独证明完整 C 语义。

即使摘要为 `ReadOnlyAccess`，本轮仍保持 Dynamic。原因是被调 Rust 函数的接口仍接收
`Ptr<T>`；若调用者同时把 allocation 生成为原生数组索引，就必须临时创建 Ptr bridge，造成
同一 mutable allocation 的静态/动态双重访问路径。本轮明确禁止该桥接。

## 13 个原 UnknownCall allocation

| Benchmark | 函数与数组 | 类型/长度 | 触发调用与源代码位置 | 效果上界 | 间接逃逸判断 | 结论 |
|---|---|---|---|---|---|---|
| aes | `do_bench::temp` | `u8[16]` | `rijndaelEncrypt(..., temp, temp)`，aes.c:1424 | `MayWrite` | 同时作为输入/输出，可能修改 | Dynamic |
| aes | `do_bench::ckey` | `u32[60]` | `rijndaelKeySetupEnc(ckey,...)`、`rijndaelEncrypt(ckey,...)`，1422/1424 | 保守 `MayEscape` | 内部复杂转发，当前摘要不能证明不逃逸 | Dynamic |
| almabench | `bench::position` | `f64[3]` | `radecdist(pv, position)`，almabench.c:340 | `MayWrite` | 输出参数被写 | Dynamic |
| almabench | `bench::jd` | `f64[2]` | `planetpv(jd,p,pv)`，almabench.c:339 | `ReadOnlyAccess` | 未观察到写，但接口仍是 Ptr | Dynamic |
| example | `main::arr` | `i32[10]` | `demonstrate_split_tree(arr,2)`，example.c:15 | `MayEscape` | callee 建立多个派生指针并写入 | Dynamic |
| sha1 | `do_bench::output` | `u8[20]` | `SHA1_finish(&ctx,output)`，sha1.c:219 | `UnknownEffect` | callee 继续转发指针并写结果 | Dynamic |
| sha1 | `do_bench::data` | `u8[64]` | `SHA1_add_data(&ctx,data,64)`，sha1.c:218 | `UnknownEffect` | callee 传入 memcpy 等外部调用 | Dynamic |
| sha3 | `keccak::temp` | `u8[144]` | memcpy/memset/get64le/set64le，sha3.c:135--148 | `UnknownEffect` | 外部调用与派生地址读写并存 | Dynamic |
| sha3 | `main::md` | `u8[64]` | `keccak(...,md,...)`、`memcmp(md,...)`，206--212/219 | `UnknownEffect` | 输出后又传给外部函数 | Dynamic |
| sha3 | `keccak::st` | `u64[25]` | `memset(st,...)`、`keccakf(st)`，126/131/143 | `UnknownEffect` | 外部初始化；内部函数会写 | Dynamic |
| siphash24 | `test_vectors::in` | `u8[64]` | `crypto_auth(out,in,i,k)`，siphash24.c:224 | 保守 `MayEscape` | callee 内部形成/传播派生指针 | Dynamic |
| siphash24 | `speed_test::k` | `u8[16]` | `crypto_auth(out,testdata,100,k)`，siphash24.c:246 | `ReadOnlyAccess` | 只读上界，但接口仍是 Ptr | Dynamic |
| siphash24 | `speed_test::out` | `u8[8]` | 同一 `crypto_auth` 调用 | `MayWrite` | 输出参数被写 | Dynamic |

“GCC 能运行”或函数参数声明为 `const` 都没有被当作 StaticDirect 的充分条件。特别是
`ReadOnlyAccess` 仍需要跨函数表示一致性和生命周期证明。

## 别名与逃逸处理

调用点只在以下条件全部满足时记录 `NoAccessToAllocation`：实参结果不是指向候选 allocation
的 pointer/array；此前没有把地址赋给指针别名、结构体字段、全局或其他对象；没有跨类型
cast 或无法解释的指针运算。若地址已经逃逸，后续函数指针调用即使参数文本中没有数组名，
也记为 `UnknownEffect`，不会错误声称调用无关。

任何非 `NoAccessToAllocation` 调用仍使整个 allocation 回退。分析失败不会终止翻译，原有
`Ptr<T>` Runtime 路径保持不变。

## 新增测试

在 `tests/static_direct/` 新增十类调用测试：

1. 数组只以标量元素参与调用；
2. 两个数组中只有直接传入调用的一个回退；
3. 本地函数与目标 allocation 无关；
4. 数组地址传给未知外部函数；
5. 地址经指针别名传入；
6. 地址保存到结构体对象；
7. 地址经别名进入函数指针调用；
8. 被调函数返回数组派生指针；
9. 被调函数写数组；
10. 多个和嵌套标量调用。

测试同时比较 C/Rust stdout 字节、退出码，并检查生成源码和分类日志。加上 P0-2E.2 用例，
`test_static_direct.sh` 当前共 19 个程序，全部通过。`selective_call` 明确验证同一函数内
`related` 为 Dynamic、`independent` 为 StaticDirect，但二者不是同一 allocation。

## 正确性回归

执行命令：

```text
opam exec --switch=rcompcerto -- make -j2 ccomp
python3 -m unittest discover -s tests -v
sh tests/test_rustlight_export.sh
sh tests/test_string_literals.sh
sh tests/test_static_union.sh
sh tests/test_runtime_ptr.sh
sh tests/test_static_direct.sh
python3 benchmark.py --keep-failures --results /tmp/clight2rust-effects-baseline.csv
python3 benchmark.py --static-direct --keep-failures --results /tmp/clight2rust-effects-enabled.csv
git diff --check
```

两种 benchmark 模式均为 `PASS=24, RUST_RUNTIME_FAIL=1 (vmach)`；25 项均翻译并通过 Rust
编译。CSV 与 JSON 的 benchmark/status 逐项一致。没有修改 vmach、Runtime 或严格比较规则。

## 覆盖率和代码指标

| 指标 | P0-2E.2 | P0-2E.3 |
|---|---:|---:|
| 候选 allocation | 15 | 15 |
| StaticDirect | 1 | 1 |
| Dynamic | 14 | 14 |
| `UnknownCall` | 13 | 0 |
| `CallReceivesAllocation` | 0 | 13 |
| `UnsupportedElementType` | 1 | 1 |
| StaticDirect 静态访问点 | 83 | 83 |

本轮没有新的 benchmark allocation 命中，因此没有新增 Ptr 调用点减少，也没有启动新的性能
对照实验。sha3 的代码生成保持 P0-2E.2 数值：load -49、store -34、offset -34、clone 0；
unsafe 仍为 16→16，源码 62,100→60,195 bytes。先前 sha3 约 37.2% 的探索性改善保留，
但不作为本轮新增收益，也不覆盖 P0-2C 的 12.6742x 正式基线。

静态调用点减少不等于动态执行次数减少。

## 限制与下一步

- 摘要是直接调用、参数级的语法上界；递归、函数指针、外部函数和复杂转发保持 Unknown。
- 没有 points-to 集合、字段敏感别名分析或跨函数 allocation identity。
- 当前不能把 ReadOnly callee 自动改成接受 Rust slice，也不能证明调用期间不存在其他 Ptr 路径。
- 只读与可写摘要尚未形式化；不能据此声称新的语义保持定理。

下一步若继续提高覆盖率，最先需要的不是 StaticSplit，而是“整条调用链统一选择表示”的函数
签名特化：调用者和被调者共同使用 slice/array，且失败时整体回退。StaticSplit 只有在进一步
具备 region、不重叠证明和统一借用状态后才值得接入；现在直接实现会把表示转换与区域切分两类
风险叠加在一起。
