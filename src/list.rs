//! One list over bytes: a lock-free skip list in an arena.
//!
//! It knows nothing of the types of keys and values, and not whether other threads are there: the
//! order of the keys, the memory, and whether an entry has a version are parameters.

mod node;
mod order;

pub use node::Direction;
pub use order::{Ascend, Descend, Order};

#[cfg(test)]
mod tests;
