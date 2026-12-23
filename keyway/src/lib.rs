//! What the parts of a storage engine have to agree on.
//!
//! A memtable, a log, a table on disk and the store above them are separate crates, and each of
//! them can be used alone. They work together because they mean the same by these things:
//!
//! - [`Equivalentor`], [`Comparator`] and [`Order`]: when two keys are the same, how they stand to each
//!   other, and an order that files can rely on;
//! - [`Key`], [`Stamp`], [`Value`] and [`Entry`]: a key with its version, and what stands there;
//! - [`Stored`]: how the type of a key or a value becomes bytes, and what the bytes are read as;
//! - [`Out`]: where bytes are written that are not initialised yet;
//! - [`Cursor`]: how one goes along the entries, in memory and on a disk;
//! - [`Checksum`]: how damage is found.
//!
//! All traits are safe to implement. **A wrong implementation gives wrong answers, never wrong
//! memory**, and code that uses one must not rest a safety argument on it.
#![cfg_attr(not(feature = "std"), no_std)]
#![cfg_attr(docsrs, feature(doc_cfg))]
#![cfg_attr(docsrs, allow(unused_attributes))]
#![deny(missing_docs)]

#[cfg(all(not(feature = "std"), feature = "alloc"))]
extern crate alloc as std;

#[cfg(feature = "std")]
extern crate std;

pub mod check;

mod checksum;
mod cursor;
mod key;
mod order;
mod out;
mod stored;

pub use checksum::{Checksum, Crc32c};
pub use cursor::{Blocking, Cursor, Stop};
pub use key::{Entry, Key, Kind, Stamp, Value};
pub use order::{Ascend, Comparator, Descend, Direction, Equivalentor, Natural, Order};
pub use out::{Invalid, Out, fill};
pub use stored::{Stored, with_bytes};
