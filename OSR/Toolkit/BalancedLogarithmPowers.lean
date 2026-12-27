module

public import OSR.Toolkit.LinearCombination

/-! # Reciprocal powers in logarithm rewrites -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

section
variable {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I}

theorem balanced_log_reciprocal (L : InterpretationLaws I P)
    (negPow : ∀ u n, P.powDefined u (-n) → P.powDefined u n ∧ P.pow u (-n) = (P.pow u n)⁻¹)
    {u n mn : K} (h : n + mn = 0) (hd : P.powDefined u mn) :
    P.powDefined u n ∧ P.pow u n ≠ 0 ∧
      P.pow u mn = (P.pow u n)⁻¹ := by
  have hm : mn = -n := eq_neg_of_add_eq_zero_right h
  subst mn
  obtain ⟨hp, he⟩ := negPow u n hd
  exact ⟨hp, L.pow_ne hp, he⟩

end

theorem balanced_log_real_reciprocal (u n : ℝ) (h : PowerExtension.real.powDefined u (-n)) :
    PowerExtension.real.powDefined u n ∧ PowerExtension.real.pow u (-n) = (PowerExtension.real.pow u n)⁻¹ := by
  rcases h with hu | ⟨hu, k, hk⟩
  · exact ⟨Or.inl hu, Real.rpow_neg hu.le n⟩
  · have hn : n = ((-k : ℤ) : ℝ) := by push_cast; linarith
    exact ⟨Or.inr ⟨hu, -k, hn⟩, by rw [show PowerExtension.real.pow u (-n) = u ^ (-n) from rfl, hk, show PowerExtension.real.pow u n = u ^ n from rfl, hn]; simp only [Real.rpow_intCast, zpow_neg, inv_inv]⟩

theorem balanced_log_complex_reciprocal (u n : ℂ) (h : PowerExtension.complex.powDefined u (-n)) :
    PowerExtension.complex.powDefined u n ∧ PowerExtension.complex.pow u (-n) = (PowerExtension.complex.pow u n)⁻¹ := by
  refine ⟨?_, Complex.cpow_neg u n⟩
  rcases h with hu | ⟨hu, k, hk⟩
  · exact Or.inl hu
  · exact Or.inr ⟨hu, -k, by push_cast; linear_combination -hk⟩

/-- A half order with all affine slopes zero; every base and log argument is one. -/
def balancedLogSample {K : Type} [Field K] (s : String) : K :=
  if s = "n" then 1 / 2 else if s = "mn" then -(1 / 2)
  else if s ∈ (["b", "d", "g", "i", "u1", "v1", "w1", "y1"] : List String) then 0 else 1

end OSR.Toolkit
