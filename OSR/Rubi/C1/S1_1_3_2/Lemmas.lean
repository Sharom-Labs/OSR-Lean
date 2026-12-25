module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.Ring.Real
import OSR.Core.FractionalEntry

@[expose] public section
noncomputable section

/-! # Section 1.1.3.2: `1 - x⁴` is positive near 0 -/

namespace OSR.Rubi.S1_1_3_2

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Near `0`, `1 - x⁴ > 0`. -/
theorem near0 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < 1 + -x ^ 4 :=
  ((by fun_prop : Continuous fun x : ℝ => 1 + -x ^ 4).tendsto 0).eventually
    (lt_mem_nhds (by norm_num))

end

end OSR.Rubi.S1_1_3_2
