# runtime/ptr.rs 恢复记录（2026-10-23）

本次恢复原有实现，没有设计新的 Ptr 语义。

## 来源与验证

- 当前 HEAD、所有本地分支/远端跟踪分支及 reflog 可达历史中，没有找到
  runtime/ptr.rs 的文件记录，也没有对应删除提交。因此普通 `git restore` 不能直接恢复。
- `git fsck --full --no-reflogs --unreachable` 找到旧 Codex snapshot 及多个失去引用的 blob。
- 使用完整 Git blob `3b80c41f21001bdc83983f4fcd98068b705f29a8` 作为基底（472 行）。
  它的前 460 行与 2026-04-10 的实际 `nl -ba runtime/ptr.rs` 输出逐行一致。
  没有采用另一份 UnsafeCell 变体，因为该变体与该读取记录不一致。
- 按原顺序重放 2026-04-24 16:08:19、16:13:06（UTC+8）两次已成功执行的历史 patch。
  每个 patch 的旧上下文均唯一、完全匹配；没有人工补写或模糊套用。
  来源为本地会话 rollout-2026-04-24T15-25-11-019dbe60-da31-7da0-bfcb-50e1901d3cf8.jsonl，
  call_GhhEFip0NfRlusVyvRFydPEC 和 call_7jzELjRGZbDdPAMSuWRRFmrH。
- 恢复后 488 行，前 120 行与 2026-04-24 修改后读取记录再次完全一致。
- SHA256：`5b009f7f7ec4f16f74a8dd83723b83770adc0816f7441fb2ff89589bf228de3d`。
- 实际运行 `rustc --crate-type=lib runtime/ptr.rs -o /tmp/clight2rust-recovered-ptr.rlib`
  成功；仅有第 487 行多余括号警告，与历史编译日志一致。未修改此警告。

## 删除时间的证据边界

2026-04-24 文件仍存在并成功编译；2026-06-11 17:01:35（UTC+8）的历史命令
`sed -n '1,220p' runtime/ptr.rs` 已报告 No such file or directory。
因此文件至少在这两个观察点之间发生过丢失，但未找到具体删除操作，不能归因于某个
commit、git clean、reset 或操作者。普通提交历史遗漏该文件意味着它缺少常规版本保护；
Git blob 和工具快照保存过内容，不代表文件曾进入当前分支正式提交。

本次恢复的是目前能根据原始记录核验的 2026-04-24 版本，不能排除丢失前另有未记录修改。
随后按用户要求恢复 callback.rs，来源与验证如下；stdio.rs 仍缺失。
P0-1 文档和实验 JSON 是恢复前的历史结果，不应据此宣称恢复后 benchmark 已通过。
恢复文件当前未暂存、未提交，原 benchmark 修改保持不变。


## callback.rs 恢复及最近 10 次提交核对

- 按用户追加请求，从 Git blob `8e2b42f51befd0bc825dd974a9f9c1e249237379`
  原样恢复 runtime/callback.rs（1408 字节），`git hash-object` 与源 blob 完全一致。
- 该版本见于多个旧 Codex snapshot，包括 2026-01-04 18:33:12（UTC+8）的
  `262f3a668f7950d0965e03698d861622fc00776d`。在已检查的对象和后续会话修改记录中
  未找到更晚的 callback.rs 实现，不能保证丢失前未发生过未记录修改。
- 通过临时 crate 同时引入 ptr.rs/callback.rs，`rustc --crate-type=lib` 编译成功。
  警告为 ptr.rs 的多余括号，以及 callback 的 extern 函数使用未指定布局的 Ptr 类型；
  本次只恢复，不修改实现或进行安全性审计。
- 对 HEAD 最近 10 次提交（38373101、f789ca3c、9afc517e、c38afa4c、b90c780b、
  2ac6144b、bd43e204、63d15dbc、d751d63c、2ea04344）逐个执行 ls-tree 和对父提交的
  diff-tree：两个路径在所有快照中均不存在，所有相应 diff 均为空。
  因此不是这 10 次提交记录了删除；工作区中未跟踪文件的丢失不会表现为删除 commit。
- 两个恢复文件当前都是未跟踪文件，未暂存、未提交。
