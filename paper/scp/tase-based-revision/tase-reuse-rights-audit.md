# TASE 图文复用与版权核查

核查日期：2026-12-09。会议论文为 *Clight2Rust: Translating a Subset of C
into Safe Rust with a Small Trusted Runtime*，DOI
`10.1007/978-3-032-30693-7_4`。

## 官方信息与判断边界

- Springer Nature Link 将其标为 TASE 2026 conference paper（LNCS 16697，
  pp. 55–72），版权页显示 “© 2027 The Author(s), under exclusive license to
  Springer Nature Switzerland AG”，并提供 RightsLink 的 “Reprints and
  permissions” 入口。该页面不是开放许可页面。
- Springer Nature Author FAQs 要求作者首先检查具体 Licence to Publish
  (LTP) 或 Copyright Transfer Statement (CTS)。公开的 book-author reuse
  guideline 允许第三方期刊文章有限复用（至多三幅图/表，或单段少于
  400 词的文字摘录），但要求基于 Version of Record、引用原文并取得
  合作者同意。
- Springer Nature 的 permissions policy 还说明：复用 Springer 已发表内容
  通常应通过 RightsLink 正式请求；需要 modification/adaptation rights 时应
  联系相应 permissions department。对 LNCS/book chapter 可联系
  `bookpermissions@springernature.com`。

公开网页不能替代三位作者签署的具体 LTP/CTS。因此下表中的“需申请”是
保守投稿状态，不构成法律意见。当前稿件只写 “adapted from ...” 并引用原
论文，没有写 “Reproduced with permission”。

官方页面：

- https://link.springer.com/chapter/10.1007/978-3-032-30693-7_4
- https://www.springernature.com/gp/partners/rights-permissions-third-party-distribution/author-faqs/27836660
- https://www.springernature.com/jp/policies/editorial-policies/third-party-permissions

## 逐项复用清单

| TASE 原始位置 | SCP 当前位置 | 方式 | 当前 credit/citation | 授权依据 | 状态 |
|---|---|---|---|---|---|
| Fig. 1, `main_final.tex:339–384`, pointer `(b,δ)` → `Ptr<T>` | `sec-runtime.tex`, Fig. `pointer-map` | 修改复用/重新绘制；按当前 Heap/Borrowed/Erased 与 range 设计重画 | caption 明确 “adapted from” 并引用 `Yao2026Clight2Rust` | 作者复用指南的有限图表额度可能适用；改绘还受 adaptation 条款约束 | **需申请/需作者核对 LTP/CTS**；建议 RightsLink，并向 book permissions 确认改绘权 |
| Fig. 2, `main_final.tex:711–763`, pipeline | `sec-overview.tex`, Fig. `workflow` | 修改复用/重新绘制；保留主链，新增 journal extensions | caption 明确 “adapted from” 并引用原论文 | 同上 | **需申请/需作者核对 LTP/CTS** |
| Algorithm 1, `main_final.tex:786–836`, `transl_expr` | `sec-translation.tex`, Algorithm 1 | 修改复用；保留递归分支，明确是 schematic pseudocode | 引导句和 caption 均引用原论文 | 算法思想本身与具体表达需区分；当前为改写，不是逐字复制 | **无法仅凭公开页面确认**；作者应核对 LTP/CTS，若出版社视为实质复用则申请 |
| Listing 1, `247–264`, Clight syntax | `sec-background.tex`, Listing `clight-expr` | 原样/轻微格式化复用 | 章节说明来自会议稿，Introduction 已引用原论文 | 形式定义存在表达版权与软件许可双重问题 | **需作者核对 LTP/CTS 和代码许可** |
| Listing 2, `269–286`, Rustlight syntax | 同节 Listing `rustlight-expr` | 原样/轻微格式化复用，且明确是 excerpt | 同上 | 同上 | **需作者核对** |
| Listing 3, `480–491`, dynamic-offset C | `sec-overview.tex`, Listing `c-example` | 修改复用（函数名简化） | 该小节明示 original paper example | 有限短代码复用是否落入文字摘录额度，公开规则未明确 | **无法核实；建议在 RightsLink 请求中一并列明** |
| Listing 4, `497–509`, static-only impasse | 同节 Listing `static-rejection` | 修改复用，明确 schematic，不再冒充工具字面输出 | 原例上下文引用会议论文 | 同上 | **无法核实；建议一并列明** |
| Listing 5, `515–529`, Runtime-backed Rust | 同节 Listing `runtime-example` | 修改复用，更新当前 API | 原例上下文引用会议论文 | 同上 | **无法核实；建议一并列明** |
| Listings 6–8, `541–566`, alias C/deep-copy/Ptr | `sec-runtime.tex`, Listings `alias-c`–`alias-ptr` | 修改复用，保留三段论证角色 | 小节明示 retained from conference；前后图引用原论文 | 多段短代码累计复用需结合完整数量判断 | **需作者核对；建议权限请求列出全部 listing** |
| Listings 9–10, `571–588`, pointer arithmetic/ownership | 同节 Listings `offset-c`, `offset-ptr` | 修改复用并更新 API 说明 | 同上 | 同上 | **需作者核对** |
| Listings 11–13, `593–622`, lifetime extension | 同节 Listings `lifetime-c`–`lifetime-ptr` | 修改复用 | 同上 | 同上 | **需作者核对** |
| Listing 14, `689–695`, array/cast sketch | 同节 Listing `array-cast` | 大幅改写；用当前 erased-owner/cast API 取代过时 trait sketch | 文中明示保留 technical role，非原代码逐字复制 | 新表达主要基于当前实现，但仍源自会议论证结构 | **修改复用；作者核对后决定是否列入申请** |
| Introduction、pointer motivation、four-level translation、limitations 等主要段落 | `sec-introduction.tex`, `sec-translation.tex`, `sec-runtime.tex`, `sec-limitations-source.tex` | 重新撰写并更新事实，不作长段逐字复制 | 首页脚注、Introduction 和各相关位置引用会议论文 | 作者指南允许有限文字摘录；本稿目标是改写而非摘录 | **当前未发现长段 verbatim reuse；最终仍需作者用 Version of Record 核对** |

## 投稿前作者必须完成

1. 查找并阅读三位作者签署的 LTP/CTS，确认第三方 Elsevier 期刊中的图、
   算法和代码 listing 复用权。
2. 通过章节页面的 RightsLink 提交两张改绘图及必要算法/listing 的权限申请，
   或取得 Springer 书籍权限部门的书面确认；保存许可证和规定的 credit line。
3. 若许可要求指定措辞，再把准确 credit line 加入 caption。未取得书面许可前
   不得写 “Reproduced with permission”。
4. 取得所有共同作者对复用和期刊扩展投稿的最终同意。
