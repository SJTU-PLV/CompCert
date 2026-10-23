# P0-1.7A：`Ptr<T>` 跨类型 cast 的字节范围语义

## 原实现与问题

`Ptr<T>` 原先包含 `owner`、`offset: isize` 和 `len: Option<usize>`。`offset` 与 `len` 都以当前 `T` 的元素为单位；Heap owner 保存 `Rc<RefCell<Box<[T]>>>`，Borrowed owner保存 `NonNull<T>`、元素数和一个动态借用标记。`offset()` 只改变元素偏移，`load/store` 在 `offset + index` 上按元素检查边界。

原 `cast<U>()` 直接执行 `mem::transmute(self.clone())`。它既没有把 `len` 和 `offset` 从 `sizeof(T)` 换算到 `sizeof(U)`，也会把 Heap 的 `Rc<RefCell<Box<[T]>>>` 解释成 `Rc<RefCell<Box<[U]>>>`。前者导致 sha1 把 `uint32_t[2]` 转成字节指针后仍只有长度 2；后者会丢失正确的分配类型和析构布局。

sha1 的具体路径是：

```text
ctx->length: uint32_t[2]                 8 bytes
  -> SHA1_copy_and_swap(void *src, ...)
  -> generated Ptr<c_void>
  -> cast::<u8>()
  -> s.load(3)
```

索引 3 位于原对象的 8 字节范围内，对 `u8` 对齐和位模式均有效；旧 cast 却保留 `len = 2`，因此错误拒绝访问。

## 新的数据流和不变量

```text
from_ref / from_raw_parts / alloc
        |
        v
typed Heap or Borrowed owner
  base + element len + element offset
        |
        | cast<T -> U>
        v
Erased owner
  byte base
  allocation byte length
  original Heap keepalive (when applicable)
  shared dynamic borrow flag
  U-element offset and floor(byte_len / sizeof(U))
        |
        v
load/store/with_ref/with_mut
  checked U range -> aligned typed raw access
```

保持的不变量：

1. Erased owner 的 `byte_len` 是原分配或借用范围的字节数，cast 不向上取整。
2. `offset` 仍以当前指针元素类型计数，但 cast 先换算成字节，再要求能被目标元素大小整除。
3. Heap cast 保存 `Rc<dyn Any>` keepalive，原分配最终仍按原始 `T` 布局析构。
4. typed 与 erased 视图共享同一个 `Rc<RefCell<()>>` 动态借用标记。
5. cast 检查目标基址对齐、零大小类型和算术溢出。
6. 不可整除的尾部字节不构成完整目标元素；目标长度向下取整。
7. one-past 地址允许形成，但 `load/store` 仍拒绝解引用。
8. 负 offset 可以跨同尺寸类型 cast 保留，实际解引用仍必须回到合法范围。这维持了 bisect 的既有 1-based 指针用法，没有处理 vmach 的负偏移问题。

`usize::MAX` 继续作为外部未知范围的既有哨兵，cast 时不会参与会溢出的乘法。此类指针没有可证明的实际上界，是 FFI 兼容限制，不等同于已验证的无限分配。

## qsort/bsearch callback 范围

严格字节范围暴露了 callback trampoline 原先把每个 `void *` 比较参数固定声明为 1 字节的问题。qsort/bsearch 本身提供元素大小，因此 wrapper 现在通过 `with_void_comparator_sized` 把该大小传给 trampoline。callback 调用目标和嵌套恢复语义未改变，只补充 `Ptr<c_void>` 的真实元素字节范围，并对 `size_t -> usize` 转换检查溢出。

## 独立 Runtime 测试

`tests/runtime_ptr.rs` 共 10 项，覆盖：

- 两个 `u32` 转换为 8 个可访问的 `u8`；
- 最后一个有效字节与第一个越界字节；
- 非零 offset 的单位换算；
- 字节指针转换回 `u32`；
- 未对齐或不能表示的 offset 转换被拒绝；
- 6 字节转 `u32` 时只得到一个完整元素；
- Heap allocation identity 和跨 cast 动态借用共享；
- 原有 load/store；
- one-past 地址可形成但不可解引用；
- 负 offset 的同尺寸 cast 不扩大可解引用范围。

执行 `sh tests/test_runtime_ptr.sh`，10/10 通过。

## 端到端结果

sha1 单项严格比较通过。全量结果为 24 PASS、1 RUST_RUNTIME_FAIL；唯一失败仍是 vmach 的负偏移 Runtime 检查。C 编译、C 运行、翻译和 Rust 编译均为 25/25，Rust 正常运行且 stdout/退出码严格一致为 24/25。

全量 CSV 与 JSON：`/tmp/clight2rust-p017a.csv`、`/tmp/clight2rust-p017a.json`。

## 安全边界

本轮在 Erased owner 的 `load/store/with_ref/with_mut/as_ptr/row` 中增加了类型化 raw pointer 操作。这些 unsafe 由字节边界、对齐检查、Heap keepalive 和共享动态借用标记保护，但仍依赖调用方保证目标类型位模式有效、内存已初始化、借用来源在 Borrowed Ptr 存续期间有效，并符合 C 的有效类型/别名约束。

当前 `Ptr<T>` 是无生命周期参数的兼容 Runtime，`from_ref_const` 仍能形成具有写接口的 `Ptr`，外部未知长度使用 `usize::MAX`，`free` 与 Rc alias 的 C 生命周期也未被形式化建模。因此 sha1 通过不能证明整个 Ptr 内存模型安全。

当前 stable Rust 1.94.0 不提供 Miri 组件，`cargo miri --version` 报告该组件不可用，本轮没有声称通过 Miri。
