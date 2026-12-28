module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms
import OSR.FractionalPower.Toolkit
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Splitting a real square root of a quadratic with zero constant term -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem quadratic_factors_of_nonpositive_leading_coefficient {b c x : ℝ} (hc : c ≤ 0)
    (hQ : 0 < b * x + c * x ^ 2) :
    b ≠ 0 ∧ 0 < b * x ∧ 0 < 1 + c * b⁻¹ * x ∧ b * x + c * x ^ 2 = b * x * (1 + c * b⁻¹ * x) := by
  have h1 : c * x ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg x)
  have hbx : 0 < b * x := by linarith
  have hb : b ≠ 0 := by rintro rfl; simp at hbx
  have e : b * x + c * x ^ 2 = b * x * (1 + c * b⁻¹ * x) := by field_simp
  exact ⟨hb, hbx, pos_of_mul_pos_right (e ▸ hQ) hbx.le, e⟩

/-- The source square root forces both written factors to be positive when `c ≤ 0`. -/
def rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient : CalculusRule := { rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting with
  id := "integration.rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:76"
  conditions := [.ge (.int 0) (.var "c")] }

theorem rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient_holds_real : rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient.conditions
    rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient.body rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient.result
      rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient.integrals
  intro env hcs t hF
  simp [rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient, rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_root_two_eq, Toolkit.real_root_defined_two_iff] at *
  have hc : c ≤ 0 := hcs.elim (fun h => le_of_lt h) (fun h => h.symm.le)
  obtain ⟨hD, hR, hS⟩ := hF
  have hQ : ∀ᶠ x in 𝓝 t, 0 < b * x + c * x ^ 2 := hS.mono fun x h => by
    apply Real.sqrt_ne_zero'.1
    rcases h with h | h | h; exacts [h, h.ne', h.1]
  have hP := hQ.mono fun x h => quadratic_factors_of_nonpositive_leading_coefficient hc h
  refine ⟨⟨hD, ⟨hP.mono fun x h => h.2.1.le, Or.inl hP.self_of_nhds.1,
    hP.mono fun x h => h.2.2.1.le⟩, hP.mono fun x h =>
      Or.inl ⟨Real.sqrt_ne_zero'.2 h.2.1, Real.sqrt_ne_zero'.2 h.2.2.1⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  obtain ⟨-, hbx, -, e⟩ := hP.self_of_nhds
  rw [e, Real.sqrt_mul hbx.le]

/-- The source square root forces both written factors to be positive when `c ≤ 0`. -/
def rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient : CalculusRule := { rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:87"
  conditions := [.ge (.int 0) (.var "c")] }

theorem rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient_holds_real : rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewritingAtNonpositiveLeadingCoefficient_holds_real

end OSR.Rubi
