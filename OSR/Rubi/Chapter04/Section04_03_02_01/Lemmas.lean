module

public import OSR.Interp
import OSR.Core.FractionalEntry
import OSR.Toolkit.Tangent

@[expose] public section
noncomputable section

/-! # Section 4.3.2.1: more integer exponents -/

namespace OSR.Rubi.Section04_03_02_01

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem exists_intValue_neg_two : ∃ n, intValue? (-2 : ℂ) = some n := Toolkit.exists_intValue_of_eq_intCast _ (-2) (by norm_num)

theorem two_is_nonneg_integer : ∃ n, intValue? (2 : ℂ) = some n ∧ 0 ≤ n :=
  ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩

end

end OSR.Rubi.Section04_03_02_01
