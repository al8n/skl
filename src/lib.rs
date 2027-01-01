#![doc = include_str!("../README.md")]
#![cfg_attr(not(all(feature = "std", test)), no_std)]
#![cfg_attr(docsrs, feature(doc_cfg))]
#![cfg_attr(docsrs, allow(unused_attributes))]
#![deny(missing_docs)]

#[cfg(not(feature = "std"))]
extern crate alloc as std;

#[cfg(feature = "std")]
extern crate std;





pub mod error;
pub mod options;
  }
}


#[inline]
pub(crate) const fn splitmix64(mut x: u64) -> u64 {
  x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
  x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
  x ^ (x >> 31)
}

#[cfg(feature = "std")]
#[inline]
}

#[cfg(not(feature = "std"))]
#[inline]
  use core::sync::atomic::{AtomicU64, Ordering};


}

    }
      }
    }
  }

  }
}
