module

public import OSR.FractionalPower.Semantics
import OSR.FractionalPower.Toolkit

@[expose] public section
noncomputable section

/-! # Section 1.2.1.3: adding real exponents -/

namespace OSR.Rubi.Section01_02_01_03

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem real_pow_add (u m n : ℝ) (hm : PowerExtension.real.powDefined u m)
    (hn : PowerExtension.real.powDefined u n) : PowerExtension.real.powDefined u (m + n) ∧
    PowerExtension.real.pow u (m + n) = PowerExtension.real.pow u m * PowerExtension.real.pow u n := by
  by_cases hu : 0 < u
  · exact ⟨Or.inl hu, Real.rpow_add hu m n⟩
  obtain ⟨h0, j, rfl⟩ := hm.resolve_left hu
  obtain ⟨-, k, rfl⟩ := hn.resolve_left hu
  exact ⟨Or.inr ⟨h0, j + k, by push_cast; rfl⟩,
    by rw [← Int.cast_add, PowerDerivativeLaws.real.pow_int, PowerDerivativeLaws.real.pow_int, PowerDerivativeLaws.real.pow_int, zpow_add₀ h0]⟩

end

end OSR.Rubi.Section01_02_01_03
