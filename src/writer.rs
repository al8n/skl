macro_rules! __define_generic_writer {
  (sync, $methods:ident) => {
    /// Borrowed per-writer handle backed by a local `SubBump` chunk and a persistent finger splice.
    ///
    /// Amortizes atomic bump allocations across sequential and batch writes while remaining
    /// `Send + !Sync + UnwindSafe`.
    pub struct Writer<'a, K: ?Sized, V: ?Sized, C = Ascend> {
      map: &'a SkipMap<K, V, C>,
      sub: rarena_allocator::offset::SubBump<'a, crate::sync::Arena>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<K: ?Sized, V: ?Sized, C> core::fmt::Debug for Writer<'_, K, V, C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Writer")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<'a, K: ?Sized, V: ?Sized, C> Writer<'a, K, V, C> {
      /// Flushes any unused local `SubBump` chunk remainder back to the arena and returns the
      /// number of bytes flushed.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        self.sub.flush()
      }

      /// Returns a snapshot of the writer's local `SubBump` chunk state.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        Some(self.sub.stats())
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &'a SkipMap<K, V, C> {
        self.map
      }
    }

    impl<'a, K, V, C> Writer<'a, K, V, C>
    where
      K: ?Sized + dbutils::types::Type + 'static,
      V: ?Sized + dbutils::types::Type + 'static,
    {
      $methods!(sync, 'a);
    }

    /// Owned per-writer handle holding a cloned [`SkipMap`], a local `SubBumpOwned` chunk, and a
    /// persistent finger splice.
    ///
    /// Suitable for thread-local or worker-pool storage (`'static`, `Send + !Sync + UnwindSafe`).
    pub struct WriterOwned<K: ?Sized, V: ?Sized, C = Ascend> {
      // Field order ensures the sub-bump chunk flushes before the cloned map handle drops.
      sub: rarena_allocator::offset::SubBumpOwned<crate::sync::Arena>,
      map: SkipMap<K, V, C>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<K: ?Sized, V: ?Sized, C> core::fmt::Debug for WriterOwned<K, V, C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("WriterOwned")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<K: ?Sized, V: ?Sized, C> WriterOwned<K, V, C> {
      /// Flushes any unused local `SubBumpOwned` chunk remainder back to the arena and returns the
      /// number of bytes flushed.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        self.sub.flush()
      }

      /// Returns a snapshot of the writer's local `SubBumpOwned` chunk state.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        Some(self.sub.stats())
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &SkipMap<K, V, C> {
        &self.map
      }
    }

    impl<K, V, C> WriterOwned<K, V, C>
    where
      K: ?Sized + dbutils::types::Type + 'static,
      V: ?Sized + dbutils::types::Type + 'static,
    {
      $methods!(sync, '_);
    }

    impl<K: ?Sized, V: ?Sized, C> SkipMap<K, V, C> {
      /// Creates a borrowed [`Writer`] with an adaptive default `SubBump` chunk size.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer(&self) -> Result<Writer<'_, K, V, C>, crate::error::Error> {
        let cap = rarena_allocator::offset::Allocator::capacity(crate::allocator::Sealed::arena(
          &self.0.arena,
        ));
        self.writer_with_chunk_size(crate::writer::default_writer_chunk_size(cap))
      }

      /// Creates a borrowed [`Writer`] using an explicit `SubBump` refill `chunk_size`.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<Writer<'_, K, V, C>, crate::error::Error> {
        let sub = rarena_allocator::offset::Allocator::sub_bump(
          crate::allocator::Sealed::arena(&self.0.arena),
          chunk_size,
        )?;
        Ok(Writer {
          map: self,
          sub,
          ins: crate::Inserter::default(),
        })
      }

      /// Creates an owned [`WriterOwned`] backed by a cloned map handle and an adaptive default
      /// `SubBumpOwned` chunk size.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned(&self) -> Result<WriterOwned<K, V, C>, crate::error::Error>
      where
        C: Clone,
      {
        let cap = rarena_allocator::offset::Allocator::capacity(crate::allocator::Sealed::arena(
          &self.0.arena,
        ));
        self.writer_owned_with_chunk_size(crate::writer::default_writer_chunk_size(cap))
      }

      /// Creates an owned [`WriterOwned`] backed by a cloned map handle and an explicit
      /// `SubBumpOwned` refill `chunk_size`.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<WriterOwned<K, V, C>, crate::error::Error>
      where
        C: Clone,
      {
        let sub = rarena_allocator::offset::Allocator::sub_bump_owned(
          crate::allocator::Sealed::arena(&self.0.arena),
          chunk_size,
        )?;
        Ok(WriterOwned {
          sub,
          map: self.clone(),
          ins: crate::Inserter::default(),
        })
      }
    }
  };
  (unsync, $methods:ident) => {
    /// Borrowed single-threaded writer handle with a persistent finger splice and direct arena
    /// allocation.
    pub struct Writer<'a, K: ?Sized, V: ?Sized, C = Ascend> {
      map: &'a SkipMap<K, V, C>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<K: ?Sized, V: ?Sized, C> core::fmt::Debug for Writer<'_, K, V, C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Writer")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<'a, K: ?Sized, V: ?Sized, C> Writer<'a, K, V, C> {
      /// No-op on single-threaded arenas (returns `0`), provided for symmetry with `sync::Writer`.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        0
      }

      /// Always returns `None` on single-threaded arenas, which allocate directly without a
      /// `SubBump` chunk.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        None
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &'a SkipMap<K, V, C> {
        self.map
      }
    }

    impl<'a, K, V, C> Writer<'a, K, V, C>
    where
      K: ?Sized + dbutils::types::Type + 'static,
      V: ?Sized + dbutils::types::Type + 'static,
    {
      $methods!(unsync, 'a);
    }

    /// Owned single-threaded writer handle holding a cloned [`SkipMap`] and a persistent finger
    /// splice with direct arena allocation.
    pub struct WriterOwned<K: ?Sized, V: ?Sized, C = Ascend> {
      map: SkipMap<K, V, C>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<K: ?Sized, V: ?Sized, C> core::fmt::Debug for WriterOwned<K, V, C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("WriterOwned")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<K: ?Sized, V: ?Sized, C> WriterOwned<K, V, C> {
      /// No-op on single-threaded arenas (returns `0`), provided for symmetry with
      /// `sync::WriterOwned`.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        0
      }

      /// Always returns `None` on single-threaded arenas, which allocate directly without a
      /// `SubBump` chunk.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        None
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &SkipMap<K, V, C> {
        &self.map
      }
    }

    impl<K, V, C> WriterOwned<K, V, C>
    where
      K: ?Sized + dbutils::types::Type + 'static,
      V: ?Sized + dbutils::types::Type + 'static,
    {
      $methods!(unsync, '_);
    }

    impl<K: ?Sized, V: ?Sized, C> SkipMap<K, V, C> {
      /// Creates a borrowed single-threaded [`Writer`].
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer(&self) -> Result<Writer<'_, K, V, C>, crate::error::Error> {
        if rarena_allocator::offset::Allocator::read_only(crate::allocator::Sealed::arena(
          &self.0.arena,
        )) {
          return Err(crate::error::Error::read_only());
        }
        Ok(Writer {
          map: self,
          ins: crate::Inserter::default(),
        })
      }

      /// Creates a borrowed single-threaded [`Writer`].
      ///
      /// `chunk_size` is accepted for API symmetry with `sync::SkipMap` and ignored because
      /// single-threaded arenas bump directly without atomic contention. Returns
      /// [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<Writer<'_, K, V, C>, crate::error::Error> {
        let _ = chunk_size;
        self.writer()
      }

      /// Creates an owned single-threaded [`WriterOwned`] backed by a cloned map handle.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned(&self) -> Result<WriterOwned<K, V, C>, crate::error::Error>
      where
        C: Clone,
      {
        if rarena_allocator::offset::Allocator::read_only(crate::allocator::Sealed::arena(
          &self.0.arena,
        )) {
          return Err(crate::error::Error::read_only());
        }
        Ok(WriterOwned {
          map: self.clone(),
          ins: crate::Inserter::default(),
        })
      }

      /// Creates an owned single-threaded [`WriterOwned`] backed by a cloned map handle.
      ///
      /// `chunk_size` is accepted for API symmetry with `sync::SkipMap` and ignored because
      /// single-threaded arenas bump directly without atomic contention. Returns
      /// [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<WriterOwned<K, V, C>, crate::error::Error>
      where
        C: Clone,
      {
        let _ = chunk_size;
        self.writer_owned()
      }
    }
  };
}

macro_rules! __define_dynamic_writer {
  (sync, $methods:ident) => {
    /// Borrowed per-writer handle backed by a local `SubBump` chunk and a persistent finger splice.
    ///
    /// Amortizes atomic bump allocations across sequential and batch writes while remaining
    /// `Send + !Sync + UnwindSafe`.
    pub struct Writer<'a, C = Ascend> {
      map: &'a SkipMap<C>,
      sub: rarena_allocator::offset::SubBump<'a, crate::sync::Arena>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<C> core::fmt::Debug for Writer<'_, C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Writer")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<'a, C> Writer<'a, C> {
      /// Flushes any unused local `SubBump` chunk remainder back to the arena and returns the
      /// number of bytes flushed.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        self.sub.flush()
      }

      /// Returns a snapshot of the writer's local `SubBump` chunk state.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        Some(self.sub.stats())
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &'a SkipMap<C> {
        self.map
      }

      $methods!(sync, 'a);
    }

    /// Owned per-writer handle holding a cloned [`SkipMap`], a local `SubBumpOwned` chunk, and a
    /// persistent finger splice.
    ///
    /// Suitable for thread-local or worker-pool storage (`'static`, `Send + !Sync + UnwindSafe`).
    pub struct WriterOwned<C = Ascend> {
      // Field order ensures the sub-bump chunk flushes before the cloned map handle drops.
      sub: rarena_allocator::offset::SubBumpOwned<crate::sync::Arena>,
      map: SkipMap<C>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<C> core::fmt::Debug for WriterOwned<C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("WriterOwned")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<C> WriterOwned<C> {
      /// Flushes any unused local `SubBumpOwned` chunk remainder back to the arena and returns the
      /// number of bytes flushed.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        self.sub.flush()
      }

      /// Returns a snapshot of the writer's local `SubBumpOwned` chunk state.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        Some(self.sub.stats())
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &SkipMap<C> {
        &self.map
      }

      $methods!(sync, '_);
    }

    impl<C> SkipMap<C> {
      /// Creates a borrowed [`Writer`] with an adaptive default `SubBump` chunk size.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer(&self) -> Result<Writer<'_, C>, crate::error::Error> {
        let cap = rarena_allocator::offset::Allocator::capacity(crate::allocator::Sealed::arena(
          &self.0.arena,
        ));
        self.writer_with_chunk_size(crate::writer::default_writer_chunk_size(cap))
      }

      /// Creates a borrowed [`Writer`] using an explicit `SubBump` refill `chunk_size`.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<Writer<'_, C>, crate::error::Error> {
        let sub = rarena_allocator::offset::Allocator::sub_bump(
          crate::allocator::Sealed::arena(&self.0.arena),
          chunk_size,
        )?;
        Ok(Writer {
          map: self,
          sub,
          ins: crate::Inserter::default(),
        })
      }

      /// Creates an owned [`WriterOwned`] backed by a cloned map handle and an adaptive default
      /// `SubBumpOwned` chunk size.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned(&self) -> Result<WriterOwned<C>, crate::error::Error>
      where
        C: Clone,
      {
        let cap = rarena_allocator::offset::Allocator::capacity(crate::allocator::Sealed::arena(
          &self.0.arena,
        ));
        self.writer_owned_with_chunk_size(crate::writer::default_writer_chunk_size(cap))
      }

      /// Creates an owned [`WriterOwned`] backed by a cloned map handle and an explicit
      /// `SubBumpOwned` refill `chunk_size`.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<WriterOwned<C>, crate::error::Error>
      where
        C: Clone,
      {
        let sub = rarena_allocator::offset::Allocator::sub_bump_owned(
          crate::allocator::Sealed::arena(&self.0.arena),
          chunk_size,
        )?;
        Ok(WriterOwned {
          sub,
          map: self.clone(),
          ins: crate::Inserter::default(),
        })
      }
    }
  };
  (unsync, $methods:ident) => {
    /// Borrowed single-threaded writer handle with a persistent finger splice and direct arena
    /// allocation.
    pub struct Writer<'a, C = Ascend> {
      map: &'a SkipMap<C>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<C> core::fmt::Debug for Writer<'_, C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Writer")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<'a, C> Writer<'a, C> {
      /// No-op on single-threaded arenas (returns `0`), provided for symmetry with `sync::Writer`.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        0
      }

      /// Always returns `None` on single-threaded arenas, which allocate directly without a
      /// `SubBump` chunk.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        None
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &'a SkipMap<C> {
        self.map
      }

      $methods!(unsync, 'a);
    }

    /// Owned single-threaded writer handle holding a cloned [`SkipMap`] and a persistent finger
    /// splice with direct arena allocation.
    pub struct WriterOwned<C = Ascend> {
      map: SkipMap<C>,
      ins: crate::Inserter<
        'static,
        <<Allocator as crate::allocator::Sealed>::Node as crate::allocator::Node>::Pointer,
      >,
    }

    impl<C> core::fmt::Debug for WriterOwned<C> {
      fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("WriterOwned")
          .field("sub_bump", &self.sub_bump_stats())
          .field("finger_height", &self.ins.height())
          .finish()
      }
    }

    impl<C> WriterOwned<C> {
      /// No-op on single-threaded arenas (returns `0`), provided for symmetry with
      /// `sync::WriterOwned`.
      #[inline]
      pub fn flush(&mut self) -> u32 {
        0
      }

      /// Always returns `None` on single-threaded arenas, which allocate directly without a
      /// `SubBump` chunk.
      #[inline]
      pub fn sub_bump_stats(&self) -> Option<crate::SubBumpStats> {
        None
      }

      /// Clears the cached finger splice so the next write descends from the skiplist head.
      #[inline]
      pub fn reset_finger(&mut self) {
        self.ins.reset();
      }

      /// Returns a shared reference to the underlying [`SkipMap`].
      #[inline]
      pub const fn map(&self) -> &SkipMap<C> {
        &self.map
      }

      $methods!(unsync, '_);
    }

    impl<C> SkipMap<C> {
      /// Creates a borrowed single-threaded [`Writer`].
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer(&self) -> Result<Writer<'_, C>, crate::error::Error> {
        if rarena_allocator::offset::Allocator::read_only(crate::allocator::Sealed::arena(
          &self.0.arena,
        )) {
          return Err(crate::error::Error::read_only());
        }
        Ok(Writer {
          map: self,
          ins: crate::Inserter::default(),
        })
      }

      /// Creates a borrowed single-threaded [`Writer`].
      ///
      /// `chunk_size` is accepted for API symmetry with `sync::SkipMap` and ignored because
      /// single-threaded arenas bump directly without atomic contention. Returns
      /// [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<Writer<'_, C>, crate::error::Error> {
        let _ = chunk_size;
        self.writer()
      }

      /// Creates an owned single-threaded [`WriterOwned`] backed by a cloned map handle.
      ///
      /// Returns [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned(&self) -> Result<WriterOwned<C>, crate::error::Error>
      where
        C: Clone,
      {
        if rarena_allocator::offset::Allocator::read_only(crate::allocator::Sealed::arena(
          &self.0.arena,
        )) {
          return Err(crate::error::Error::read_only());
        }
        Ok(WriterOwned {
          map: self.clone(),
          ins: crate::Inserter::default(),
        })
      }

      /// Creates an owned single-threaded [`WriterOwned`] backed by a cloned map handle.
      ///
      /// `chunk_size` is accepted for API symmetry with `sync::SkipMap` and ignored because
      /// single-threaded arenas bump directly without atomic contention. Returns
      /// [`Error::read_only`](crate::error::Error::read_only) if the arena is read-only.
      #[inline]
      pub fn writer_owned_with_chunk_size(
        &self,
        chunk_size: core::num::NonZeroU32,
      ) -> Result<WriterOwned<C>, crate::error::Error>
      where
        C: Clone,
      {
        let _ = chunk_size;
        self.writer_owned()
      }
    }
  };
}
