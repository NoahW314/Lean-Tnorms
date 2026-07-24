/-
Copyright (c) 2026 Noah Walker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Noah Walker
-/

import Mathlib
import Tnorms.Examples

/-!
This file gives a counterexample showing that the LinearOrder assumption in
  `continuousMul_iff_leftRightContinuousMul` can't be weakened.
-/
#synth PartialOrder (Ideal (ZMod 6))
