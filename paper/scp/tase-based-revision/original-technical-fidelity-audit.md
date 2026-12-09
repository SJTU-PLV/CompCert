# 原 TASE 技术内容忠实性检查

本报告逐项比较 `paper/clight2rustlight/main_final.tex`、当前 Rocq/OCaml/
Runtime 实现和 `paper/scp/tase-based-revision/`。检查只修正文稿，不修改实现。

## 总结

原系统仍是论文技术主体：第 2–5 节依次给出 Clight/Rustlight、完整流水线、
四级翻译与 `Ptr<T>` Runtime；Static-first、scoped access、fused access 和局部
refinement 位于其后，作为期刊扩展。TASE 的 2 张正式图、14 个有效 listing
的技术角色和 1 个有效算法均被保留。旧实验数字、未接入的 Split Tree 实现
主张和过宽正确性措辞没有被继承。

## 逐项结论与必要修订

1. **Clight 表达式语法。** 新稿保留了会议稿中的 14 个核心构造。构造类型名
   使用当前 CompCert 的 `unary_operation`/`binary_operation`，比会议稿简写
   `unary_op`/`bin_op` 更接近实现。该 listing 是 excerpt，不是完整 Clight。
2. **Rustlight expression/place。** 新稿忠实保留会议稿核心摘录，但当前
   `Rustlight.v` 还包含 `Eunit`、`Ecktag`、`Eunop`、`Eglobal`、`Eas`、
   `Esizeof`、`Ppair` 等。新稿已明确 listing 并非完整当前 datatype，避免把
   会议摘录误称为全部语法。
3. **表达式翻译。** 当前 Rocq 函数名主要为 `cexpr_to_pexpr`/
   `cexpr_to_place`，而会议 Algorithm 1 使用 `transl_expr` 和 schematic
   `Rcall`/`Rmethod`。新稿保留底向上递归、常量/临时、二元操作、解引用、
   字段等核心逻辑，但明确其为解释性伪代码，并新增会议版引用。它没有被
   描述成当前 Rocq 源码的逐字抽取。
4. **Algorithm 1 的字段分支。** 会议伪代码把字段概括为 load aggregate 后
   选 field；当前实现通常先由 `cexpr_to_place` 建立 `Pfield`。新稿使用
   `field(r1,id)` 的抽象效果，避免承诺一律先整结构体 load。实际 printer 的
   scoped field access 另在期刊优化章节说明。
5. **语句翻译。** 新稿保留赋值、set/call、条件、循环、break/continue 和
   return 的职责，并说明 pointer store 的求值顺序义务。当前实现只支持
   明确分支，其余返回 translation error；新稿没有声称 statement translation
   对所有 Clight constructs 都是 total。
6. **函数翻译。** 参数/局部环境、声明初始化、函数体和 pointer parameter
   表示均保留。新稿没有把 C 的未初始化读取描述为已保持语义，并把 read-only
   slice 参数限定为所有调用点满足 range/escape 条件的期刊扩展。
7. **程序翻译。** 全局、函数、composite、外部包装和 printer/Runtime 装配
   都有说明。具体 external injection 与 wrappers 仍是实现细节，不被提升为
   已证明的链接语义。
8. **`Ptr<T>` 设计。** 原会议的 allocation identity + logical offset 思想完整
   保留，并按当前 `Heap`、`Borrowed`、`Erased` owner、byte range、alignment、
   dynamic borrow 和 keepalive 语义更新。当前代码示例是解释性 API 片段，
   不是所有 owner 分支的完整实现。
9. **offset/alias/lifetime/cast。** 会议的三组关键案例和 cast 角色均保留。
   array/cast listing 按当前 API 修订并标注 schematic；不会把 arbitrary cast、
   pointer/integer round-trip 或 borrowed lifetime 说成自动安全。
10. **图、listing 与公式。** 两张正式图均重新绘制并保持原技术关系；14 个
    listing 的论证角色均保留。原 TASE 没有有效的 equation/align 环境，形式
    内容主要是 `(b,δ)`、语法 listing 和伪代码；新稿没有虚构额外会议定理。
11. **形式化边界。** Rocq 中存在可执行翻译定义，但没有 Clight→Rustlight→
    printer→Runtime→rustc 的端到端 simulation。期刊新增 Coq 只证明受限抽象
    模型内、CaptureSilent 等前置条件下的局部 refinement；OCaml matcher 与
    Coq judgment 的完整 correspondence 仍未证明。
12. **旧 Split Tree。** 旧 `SplitTreeOcaml.ml` 未接入实际翻译，因此新稿只把
    StaticSplit 作为未实现 future work，不删除其研究背景，也不包装为已完成。

## 真实实现与 schematic 内容的区分

- Clight/Rustlight syntax 来自 Rocq datatype 的会议摘录；新稿标注 excerpt。
- Algorithm 1 是 schematic pseudocode，不是 verbatim Rocq。
- dynamic-offset C 是研究示例；static-only Rust 是 schematic impasse；
  Runtime-backed Rust 展示 API 级转换，不保证与某次 printer 输出逐字一致。
- alias/offset/lifetime listings 展示实现设计原则；cast listing明确为
  “schematic current API”。
- 期刊优化前后 listings 同样用于说明转换规则；真实实现依据在相应源码、
  测试和 artifact 文档中。

## 需要作者最终确认的技术表述

1. 会议出版年份在 Springer citation 中为 2027（会议名为 TASE 2026）；封面、
   cover letter 和 bibliography 应采用出版方最终 citation，而不是自行统一年份。
2. `Ptr<T>` Runtime 是受信任边界而非完整形式化语义；“safe Rust”应始终与
   constructor/lifetime/layout/provenance 前置条件一起理解。
3. 23/24 是所测输入的行为一致性，不是语义保持定理。
4. 三轮性能结果均为 exploratory，不能改写为受控 formal result。

