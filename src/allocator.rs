
  pub trait Sealed:
    Sized + Clone + core::fmt::Debug + core::ops::Deref<Target = Self::Allocator>
  {
    type Meta: Meta;

    type Node: Node;

    type Allocator: ArenaAllocator;

    fn options(&self) -> &Options;

    fn arena(&self) -> &Self::Allocator;

    #[inline]
    fn reserved_bytes(&self) -> usize {
      ArenaAllocator::reserved_bytes(Deref::deref(self))
    }

    #[inline]
    fn reserved_slice(&self) -> &[u8] {
      ArenaAllocator::reserved_slice(Deref::deref(self))
    }

    #[inline]
    unsafe fn reserved_slice_mut(&self) -> &mut [u8] {
      ArenaAllocator::reserved_slice_mut(Deref::deref(self))
    }

    #[inline]
    fn unify(&self) -> bool {
      ArenaAllocator::unify(Deref::deref(self))
    }

    fn new(arena: Self::Allocator, opts: Options) -> Self;

    #[inline]
    unsafe fn encode_key_part<'a, E, F>(
      &'a self,
      res: &mut ContiguousReservation<'_, Self::Allocator>,
      part_idx: usize,
      input: KeyInput<'_, F>,
    ) -> Result<u32, E>
    where
      F: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      match input {
        KeyInput::Slice(src) => {
          if !src.is_empty() {
            res
              .part_vacant(part_idx)
              .expect("contiguous key part in bounds")
              .put_slice(src)
              .expect("contiguous key part capacity matches slice length");
          }
          Ok(src.len() as u32)
        }
        KeyInput::Builder { max_size, fill } => {
          if max_size == 0 {
            let mut dbutils_buf = VacantBuffer::new(0, NonNull::dangling());
            let _ = fill(&mut dbutils_buf)?;
            Ok(0)
          } else {
            let part_slice = res
              .part_as_uninit_bytes_mut(part_idx)
              .expect("contiguous key part in bounds");
            part_slice.fill(MaybeUninit::new(0));
            let part_ptr = part_slice.as_mut_ptr().cast::<u8>();
            let mut dbutils_buf =
              VacantBuffer::new(max_size as usize, NonNull::new_unchecked(part_ptr));
            let _ = fill(&mut dbutils_buf)?;
            Ok(dbutils_buf.len() as u32)
          }
        }
      }
    }

    #[inline]
    unsafe fn encode_value_part<'a, E, F>(
      &'a self,
      res: &mut ContiguousReservation<'_, Self::Allocator>,
      part_idx: usize,
      input: ValueInput<'_, F>,
    ) -> Result<u32, E>
    where
      F: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      match input {
        ValueInput::Slice(src) => {
          if !src.is_empty() {
            res
              .part_vacant(part_idx)
              .expect("contiguous value part in bounds")
              .put_slice(src)
              .expect("contiguous value part capacity matches slice length");
          }
          Ok(src.len() as u32)
        }
        ValueInput::Builder { max_size, fill } => {
          if max_size == 0 {
            let mut dbutils_buf = VacantBuffer::new(0, NonNull::dangling());
            let _ = fill(&mut dbutils_buf)?;
            Ok(0)
          } else {
            let part_slice = res
              .part_as_uninit_bytes_mut(part_idx)
              .expect("contiguous value part in bounds");
            part_slice.fill(MaybeUninit::new(0));
            let part_ptr = part_slice.as_mut_ptr().cast::<u8>();
            let mut dbutils_buf =
              VacantBuffer::new(max_size as usize, NonNull::new_unchecked(part_ptr));
            let _ = fill(&mut dbutils_buf)?;
            Ok(dbutils_buf.len() as u32)
          }
        }
      }
    }

    #[inline]
    unsafe fn run_zero_cap_key<'a, E, F>(&'a self, input: KeyInput<'_, F>) -> Result<(), E>
    where
      F: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      match input {
        KeyInput::Slice(src) => {
          debug_assert!(src.is_empty());
          Ok(())
        }
        KeyInput::Builder { max_size, fill } => {
          debug_assert_eq!(max_size, 0);
          let mut dbutils_buf = VacantBuffer::new(0, NonNull::dangling());
          let _ = fill(&mut dbutils_buf)?;
          Ok(())
        }
      }
    }

    #[inline]
    unsafe fn run_zero_cap_value<'a, E, F>(&'a self, input: ValueInput<'_, F>) -> Result<(), E>
    where
      F: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      match input {
        ValueInput::Slice(src) => {
          debug_assert!(src.is_empty());
          Ok(())
        }
        ValueInput::Builder { max_size, fill } => {
          debug_assert_eq!(max_size, 0);
          let mut dbutils_buf = VacantBuffer::new(0, NonNull::dangling());
          let _ = fill(&mut dbutils_buf)?;
          Ok(())
        }
      }
    }

    fn fetch_vacant_key<'a, E, S>(
      &'a self,
      src: &mut S,
      key_size: u32,
      key: impl FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    ) -> Result<VacantKeyGuard<'a, Self>, Either<E, Error>>
    where
      S: AllocSource<Self::Allocator>,
    {
      let data_offset = self.data_offset() as u32;
      if key_size == 0 {
        let mut dbutils_vk = unsafe { VacantBuffer::new(0, NonNull::dangling()) };
        let _ = key(&mut dbutils_vk).map_err(Either::Left)?;
        return Ok(VacantKeyGuard::empty(self, data_offset));
      }

      let mut vb = src
        .alloc_uninit(key_size)
        .map_err(|e| Either::Right(e.into()))?;
      let spare = vb.spare_capacity_mut();
      spare[..key_size as usize].fill(MaybeUninit::new(0));
      let ptr = spare.as_mut_ptr().cast::<u8>();
      let mut dbutils_vk =
        unsafe { VacantBuffer::new(key_size as usize, NonNull::new_unchecked(ptr)) };
      let _ = key(&mut dbutils_vk).map_err(Either::Left)?;
      let actual_len = dbutils_vk.len();
      drop(dbutils_vk);

      if actual_len == 0 {
        drop(vb);
        return Ok(VacantKeyGuard::empty(self, data_offset));
      }

      // SAFETY: All `key_size >= actual_len` bytes in `spare` were zero-initialized above.
      unsafe {
        vb.advance_init(actual_len);
      }
      let span = vb.commit_and_trim();
      Ok(VacantKeyGuard::from_published(self, span))
    }

    #[inline]
    fn allocate_header(
      &self,
      magic_version: u16,
    ) -> Result<(usize, NonNull<Self::Meta>), ArenaError> {
      // Safety: meta does not need to be dropped, and it is recoverable.
      unsafe {
        let mut meta = self.alloc::<Self::Meta>()?;
        let buf_off = meta.buffer_offset();
        let ptr_off = meta.offset();
        meta.write(Self::Meta::new(magic_version));
        meta.detach();
        drop(meta);
        if ptr_off > buf_off {
          // Zero alignment padding between the allocation start and the aligned `Meta` slot
          // so every byte in `[data_offset .. tail_end)` is initialized on disk and under MSan/Miri.
          ptr::write_bytes(self.raw_mut_ptr().add(buf_off), 0, ptr_off - buf_off);
        }
        let ptr = NonNull::new_unchecked(self.raw_mut_ptr().add(ptr_off).cast::<Self::Meta>());
        Ok((ptr_off, ptr))
      }
    }

    /// Allocates `[Node | Tower | Key | Value]` (or `[Node | Tower | Key]` / `[Node | Tower]`
    /// when `val_cap == 0`) in one contiguous uninitialized allocation.
    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn allocate_entry_node<'a, KE, VE, S, KF, VF>(
      &'a self,
      src: &mut S,
      version: Version,
      height: u32,
      key_input: KeyInput<'_, KF>,
      value_input: ValueInput<'_, VF>,
    ) -> Result<(<Self::Node as Node>::Pointer, Deallocator), Among<KE, VE, Error>>
    where
      S: AllocSource<Self::Allocator>,
      KF: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, KE>,
      VF: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, VE>,
    {
      let key_cap = key_input.reserved_size();
      let val_cap = value_input.reserved_size();
      let node_tower_size = <Self::Node as Node>::size(height as u8) as u32;

      let (layout, _) = ContiguousLayout::new()
        .push_typed::<Self::Node>()
        .map_err(|e| Among::Right(e.into()))?;
      let (layout, _) = layout
        .push_slice::<<Self::Node as Node>::Link>(height)
        .map_err(|e| Among::Right(e.into()))?;

      if val_cap > 0 {
        let (layout, _) = layout
          .push_bytes(key_cap)
          .map_err(|e| Among::Right(e.into()))?;
        let (layout, _) = layout
          .push_bytes(val_cap)
          .map_err(|e| Among::Right(e.into()))?;

        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Among::Right(e.into()))?;
        let base_offset = res.base_offset();
        let key_part_offset = res.part_offset(2).expect("key part offset");
        let val_part_offset = res.part_offset(3).expect("value part offset");

        let actual_key_len =
          unsafe { self.encode_key_part(&mut res, 2, key_input) }.map_err(Among::Left)?;
        let actual_val_len =
          unsafe { self.encode_value_part(&mut res, 3, value_input) }.map_err(Among::Middle)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Among::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        let node_key_offset = if actual_key_len == 0 {
          base_offset
        } else {
          key_part_offset
        };
        let node_val_offset = if actual_val_len == 0 {
          base_offset
        } else {
          val_part_offset
        };
        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Among::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            node_val_offset,
            actual_val_len,
            node_key_offset,
            encode_key_size_and_height(actual_key_len, height as u8),
            version,
          ));

        let published = res
          .commit_trim_last(actual_val_len)
          .map_err(|e| Among::Right(e.into()))?;
        let ptr = unsafe {
          NonNull::new_unchecked(
            self
              .arena()
              .raw_mut_ptr()
              .add(published.base_offset() as usize),
          )
        };
        let deallocator = Deallocator {
          contig: OwnedSpan {
            memory_offset: published.memory_offset(),
            memory_size: published.memory_size(),
          },
          live_contig_bytes: node_tower_size + actual_key_len + actual_val_len,
          separate_key: None,
          tail_inline_key_offset: None,
          inline_value: (actual_val_len > 0).then_some((val_part_offset, actual_val_len)),
        };

        Ok((NodePointer::new(published.base_offset(), ptr), deallocator))
      } else if key_cap > 0 {
        let (layout, _) = layout
          .push_bytes(key_cap)
          .map_err(|e| Among::Right(e.into()))?;

        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Among::Right(e.into()))?;
        let base_offset = res.base_offset();
        let key_part_offset = res.part_offset(2).expect("key part offset");

        let actual_key_len =
          unsafe { self.encode_key_part(&mut res, 2, key_input) }.map_err(Among::Left)?;
        unsafe { self.run_zero_cap_value(value_input) }.map_err(Among::Middle)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Among::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        let node_key_offset = if actual_key_len == 0 {
          base_offset
        } else {
          key_part_offset
        };
        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Among::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            base_offset,
            0,
            node_key_offset,
            encode_key_size_and_height(actual_key_len, height as u8),
            version,
          ));

        let published = res
          .commit_trim_last(actual_key_len)
          .map_err(|e| Among::Right(e.into()))?;
        let ptr = unsafe {
          NonNull::new_unchecked(
            self
              .arena()
              .raw_mut_ptr()
              .add(published.base_offset() as usize),
          )
        };
        let deallocator = Deallocator {
          contig: OwnedSpan {
            memory_offset: published.memory_offset(),
            memory_size: published.memory_size(),
          },
          live_contig_bytes: node_tower_size + actual_key_len,
          separate_key: None,
          tail_inline_key_offset: (actual_key_len > 0).then_some(key_part_offset),
          inline_value: None,
        };

        Ok((NodePointer::new(published.base_offset(), ptr), deallocator))
      } else {
        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Among::Right(e.into()))?;
        let base_offset = res.base_offset();

        unsafe { self.run_zero_cap_key(key_input) }.map_err(Among::Left)?;
        unsafe { self.run_zero_cap_value(value_input) }.map_err(Among::Middle)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Among::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Among::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            base_offset,
            0,
            base_offset,
            encode_key_size_and_height(0, height as u8),
            version,
          ));

        let published = res.commit();
        let ptr = unsafe {
          NonNull::new_unchecked(
            self
              .arena()
              .raw_mut_ptr()
              .add(published.base_offset() as usize),
          )
        };
        let deallocator = Deallocator {
          contig: OwnedSpan {
            memory_offset: published.memory_offset(),
            memory_size: published.memory_size(),
          },
          live_contig_bytes: node_tower_size,
          separate_key: None,
          tail_inline_key_offset: None,
          inline_value: None,
        };

        Ok((NodePointer::new(published.base_offset(), ptr), deallocator))
      }
    }

    /// Allocates `[Node | Tower | Value]` (or `[Node | Tower]` when `val_cap == 0`) referencing
    /// an already-allocated key (`Key::Pointer` or `Key::Vacant`).
    #[inline]
    #[allow(clippy::too_many_arguments)]
    fn allocate_value_node<'a, E, S, VF>(
      &'a self,
      src: &mut S,
      version: Version,
      height: u32,
      key_offset: u32,
      key_len: u32,
      mut vacant_key: Option<VacantKeyGuard<'a, Self>>,
      value_input: ValueInput<'_, VF>,
    ) -> Result<(<Self::Node as Node>::Pointer, Deallocator), Either<E, Error>>
    where
      S: AllocSource<Self::Allocator>,
      VF: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      let val_cap = value_input.reserved_size();
      let node_tower_size = <Self::Node as Node>::size(height as u8) as u32;

      let (layout, _) = ContiguousLayout::new()
        .push_typed::<Self::Node>()
        .map_err(|e| Either::Right(e.into()))?;
      let (layout, _) = layout
        .push_slice::<<Self::Node as Node>::Link>(height)
        .map_err(|e| Either::Right(e.into()))?;

      let (published, actual_val_len, val_part_offset) = if val_cap > 0 {
        let (layout, _) = layout
          .push_bytes(val_cap)
          .map_err(|e| Either::Right(e.into()))?;
        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Either::Right(e.into()))?;
        let base_offset = res.base_offset();
        let val_part_offset = res.part_offset(2).expect("value part offset");

        let actual_val_len =
          unsafe { self.encode_value_part(&mut res, 2, value_input) }.map_err(Either::Left)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Either::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        let node_val_offset = if actual_val_len == 0 {
          base_offset
        } else {
          val_part_offset
        };
        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Either::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            node_val_offset,
            actual_val_len,
            key_offset,
            encode_key_size_and_height(key_len, height as u8),
            version,
          ));

        let published = res
          .commit_trim_last(actual_val_len)
          .map_err(|e| Either::Right(e.into()))?;
        (published, actual_val_len, val_part_offset)
      } else {
        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Either::Right(e.into()))?;
        let base_offset = res.base_offset();

        unsafe { self.run_zero_cap_value(value_input) }.map_err(Either::Left)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Either::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Either::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            base_offset,
            0,
            key_offset,
            encode_key_size_and_height(key_len, height as u8),
            version,
          ));

        (res.commit(), 0, base_offset)
      };

      let separate_key = vacant_key
        .as_mut()
        .and_then(VacantKeyGuard::disarm_into_separate_key);
      let ptr = unsafe {
        NonNull::new_unchecked(
          self
            .arena()
            .raw_mut_ptr()
            .add(published.base_offset() as usize),
        )
      };
      let deallocator = Deallocator {
        contig: OwnedSpan {
          memory_offset: published.memory_offset(),
          memory_size: published.memory_size(),
        },
        live_contig_bytes: node_tower_size + actual_val_len,
        separate_key,
        tail_inline_key_offset: None,
        inline_value: (actual_val_len > 0).then_some((val_part_offset, actual_val_len)),
      };

      Ok((NodePointer::new(published.base_offset(), ptr), deallocator))
    }

    /// Allocates `[Node | Tower | Key]` (or `[Node | Tower]` when `key_cap == 0`) for a tombstone
    /// node with an inline key.
    #[inline]
    fn allocate_tombstone_node_with_key<'a, E, S, KF>(
      &'a self,
      src: &mut S,
      version: Version,
      height: u32,
      key_input: KeyInput<'_, KF>,
    ) -> Result<(<Self::Node as Node>::Pointer, Deallocator), Either<E, Error>>
    where
      S: AllocSource<Self::Allocator>,
      KF: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      let key_cap = key_input.reserved_size();
      let node_tower_size = <Self::Node as Node>::size(height as u8) as u32;

      let (layout, _) = ContiguousLayout::new()
        .push_typed::<Self::Node>()
        .map_err(|e| Either::Right(e.into()))?;
      let (layout, _) = layout
        .push_slice::<<Self::Node as Node>::Link>(height)
        .map_err(|e| Either::Right(e.into()))?;

      let (published, actual_key_len, tail_inline_key_offset) = if key_cap > 0 {
        let (layout, _) = layout
          .push_bytes(key_cap)
          .map_err(|e| Either::Right(e.into()))?;
        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Either::Right(e.into()))?;
        let base_offset = res.base_offset();
        let key_part_offset = res.part_offset(2).expect("key part offset");

        let actual_key_len =
          unsafe { self.encode_key_part(&mut res, 2, key_input) }.map_err(Either::Left)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Either::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        let node_key_offset = if actual_key_len == 0 {
          base_offset
        } else {
          key_part_offset
        };
        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Either::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            base_offset,
            <Self::Node as Node>::ValuePointer::REMOVE,
            node_key_offset,
            encode_key_size_and_height(actual_key_len, height as u8),
            version,
          ));

        let published = res
          .commit_trim_last(actual_key_len)
          .map_err(|e| Either::Right(e.into()))?;
        (
          published,
          actual_key_len,
          (actual_key_len > 0).then_some(key_part_offset),
        )
      } else {
        let mut res = src
          .alloc_contiguous(&layout)
          .map_err(|e| Either::Right(e.into()))?;
        let base_offset = res.base_offset();

        unsafe { self.run_zero_cap_key(key_input) }.map_err(Either::Left)?;

        for slot in res
          .part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)
          .map_err(|e| Either::Right(e.into()))?
        {
          slot.write(Link::new(0, 0));
        }

        res
          .part_as_uninit_mut::<Self::Node>(0)
          .map_err(|e| Either::Right(e.into()))?
          .write(<Self::Node as Node>::new_entry(
            base_offset,
            <Self::Node as Node>::ValuePointer::REMOVE,
            base_offset,
            encode_key_size_and_height(0, height as u8),
            version,
          ));

        (res.commit(), 0, None)
      };

      let ptr = unsafe {
        NonNull::new_unchecked(
          self
            .arena()
            .raw_mut_ptr()
            .add(published.base_offset() as usize),
        )
      };
      let deallocator = Deallocator {
        contig: OwnedSpan {
          memory_offset: published.memory_offset(),
          memory_size: published.memory_size(),
        },
        live_contig_bytes: node_tower_size + actual_key_len,
        separate_key: None,
        tail_inline_key_offset,
        inline_value: None,
      };

      Ok((NodePointer::new(published.base_offset(), ptr), deallocator))
    }

    /// Allocates `[Node | Tower]` for a tombstone referencing an external key (`Key::RemovePointer`
    /// or `Key::RemoveVacant`).
    #[inline]
    fn allocate_tombstone_node<'a, S>(
      &'a self,
      src: &mut S,
      version: Version,
      height: u32,
      key_offset: u32,
      key_len: u32,
      mut vacant_key: Option<VacantKeyGuard<'a, Self>>,
    ) -> Result<(<Self::Node as Node>::Pointer, Deallocator), Error>
    where
      S: AllocSource<Self::Allocator>,
    {
      let node_tower_size = <Self::Node as Node>::size(height as u8) as u32;
      let (layout, _) = ContiguousLayout::new().push_typed::<Self::Node>()?;
      let (layout, _) = layout.push_slice::<<Self::Node as Node>::Link>(height)?;

      let mut res = src.alloc_contiguous(&layout)?;
      let base_offset = res.base_offset();

      for slot in res.part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)? {
        slot.write(Link::new(0, 0));
      }

      res
        .part_as_uninit_mut::<Self::Node>(0)?
        .write(<Self::Node as Node>::new_entry(
          base_offset,
          <Self::Node as Node>::ValuePointer::REMOVE,
          key_offset,
          encode_key_size_and_height(key_len, height as u8),
          version,
        ));

      let published = res.commit();
      let separate_key = vacant_key
        .as_mut()
        .and_then(VacantKeyGuard::disarm_into_separate_key);
      let ptr = unsafe {
        NonNull::new_unchecked(
          self
            .arena()
            .raw_mut_ptr()
            .add(published.base_offset() as usize),
        )
      };
      let deallocator = Deallocator {
        contig: OwnedSpan {
          memory_offset: published.memory_offset(),
          memory_size: published.memory_size(),
        },
        live_contig_bytes: node_tower_size,
        separate_key,
        tail_inline_key_offset: None,
        inline_value: None,
      };

      Ok((NodePointer::new(published.base_offset(), ptr), deallocator))
    }

    fn allocate_full_node(&self, max_height: u8) -> Result<<Self::Node as Node>::Pointer, Error> {
      let (layout, _) = ContiguousLayout::new().push_typed::<Self::Node>()?;
      let (layout, _) = layout.push_slice::<<Self::Node as Node>::Link>(max_height as u32)?;

      let mut res = self.arena().alloc_contiguous(&layout)?;
      let base_offset = res.base_offset();

      for slot in res.part_as_uninit_slice_mut::<<Self::Node as Node>::Link>(1)? {
        slot.write(Link::new(0, 0));
      }

      res
        .part_as_uninit_mut::<Self::Node>(0)?
        .write(<Self::Node as Node>::full(base_offset, max_height));

      let published = res.commit();
      let mem_off = published.memory_offset() as usize;
      let base_off = published.base_offset() as usize;
      if base_off > mem_off {
        unsafe {
          ptr::write_bytes(self.raw_mut_ptr().add(mem_off), 0, base_off - mem_off);
        }
      }
      let ptr = unsafe { NonNull::new_unchecked(self.arena().raw_mut_ptr().add(base_off)) };

      Ok(NodePointer::new(published.base_offset(), ptr))
    }

    #[inline]
    fn allocate_and_update_value<'a, E, S, VF>(
      &'a self,
      src: &mut S,
      node: &<Self::Node as Node>::Pointer,
      value_input: ValueInput<'_, VF>,
    ) -> Result<(), Either<E, Error>>
    where
      S: AllocSource<Self::Allocator>,
      VF: FnOnce(&mut VacantBuffer<'a>) -> Result<usize, E>,
    {
      match value_input {
        ValueInput::Slice(bytes) => {
          if bytes.is_empty() {
            node.update_value(self, node.offset(), 0);
            return Ok(());
          }
          let mut vb = src
            .alloc_uninit(bytes.len() as u32)
            .map_err(|e| Either::Right(e.into()))?;
          vb.put_slice(bytes)
            .expect("vacant buffer capacity matches slice length");
          let span = vb.commit_and_trim();
          let slack = span.memory_size() - span.len();
          if slack > 0 {
            self.increase_discarded(slack);
          }
          node.update_value(self, span.offset(), span.len());
          Ok(())
        }
        ValueInput::Builder { max_size, fill } => {
          if max_size == 0 {
            let mut dbutils_vb = unsafe { VacantBuffer::new(0, NonNull::dangling()) };
            let _ = fill(&mut dbutils_vb).map_err(Either::Left)?;
            node.update_value(self, node.offset(), 0);
            return Ok(());
          }
          let mut vb = src
            .alloc_uninit(max_size)
            .map_err(|e| Either::Right(e.into()))?;
          let spare = vb.spare_capacity_mut();
          spare[..max_size as usize].fill(MaybeUninit::new(0));
          let ptr = spare.as_mut_ptr().cast::<u8>();
          let mut dbutils_vb =
            unsafe { VacantBuffer::new(max_size as usize, NonNull::new_unchecked(ptr)) };
          let _ = fill(&mut dbutils_vb).map_err(Either::Left)?;
          let actual_len = dbutils_vb.len();
          drop(dbutils_vb);

          if actual_len == 0 {
            drop(vb);
            node.update_value(self, node.offset(), 0);
            return Ok(());
          }

          // SAFETY: All `max_size >= actual_len` bytes in `spare` were zero-initialized above.
          unsafe {
            vb.advance_init(actual_len);
          }
          let span = vb.commit_and_trim();
          let slack = span.memory_size() - span.len();
          if slack > 0 {
            self.increase_discarded(slack);
          }
          node.update_value(self, span.offset(), span.len());
          Ok(())
        }
      }
    }

    fn max_key_size(&self) -> usize;

    fn max_value_size(&self) -> usize;

    fn max_height(&self) -> Height;
  }
}

/// Generic ARENA allocator
#[derive(Debug)]
pub struct GenericAllocator<H, N, A> {
  arena: A,
  opts: Options,
  _m: PhantomData<(H, N)>,
}

impl<H, N, A: Clone> Clone for GenericAllocator<H, N, A> {
  fn clone(&self) -> Self {
    Self {
      arena: self.arena.clone(),
      opts: self.opts,
      _m: PhantomData,
    }
  }
}

impl<H, N, A> core::ops::Deref for GenericAllocator<H, N, A> {
  type Target = A;

  fn deref(&self) -> &A {
    &self.arena
  }
}

impl<H: Meta, N: Node, A: ArenaAllocator + core::fmt::Debug> Sealed for GenericAllocator<H, N, A> {
  type Meta = H;

  type Node = N;

  type Allocator = A;

  #[inline]
  fn options(&self) -> &Options {
    &self.opts
  }

  #[inline]
  fn new(arena: Self::Allocator, opts: Options) -> Self {
    Self {
      arena,
      opts,
      _m: PhantomData,
    }
  }

  #[inline]
  fn arena(&self) -> &Self::Allocator {
    &self.arena
  }

  #[inline]
  fn max_key_size(&self) -> usize {
    self.opts.max_key_size().into()
  }

  #[inline]
  fn max_value_size(&self) -> usize {
    self.opts.max_value_size() as usize
  }

  #[inline]
  fn max_height(&self) -> Height {
    self.opts.max_height()
  }
}
