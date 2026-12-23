use super::*;

node!(
  /// A raw node that does not support version.
  struct RawNode {
    flags = Flags::empty();

    {
      type Link = Link;

      type ValuePointer = UnsyncValuePointer;

      impl WithoutVersion for RawNode {}
    }
  }
);

/// The allocator used to allocate nodes in the `SkipMap`.
pub type Allocator = GenericAllocator<Meta, RawNode, Arena>;

const _: () = {
  use core::mem::{align_of, size_of};

  assert!(size_of::<RawNode>() == 16);
  assert!(align_of::<RawNode>() == 8);
};
