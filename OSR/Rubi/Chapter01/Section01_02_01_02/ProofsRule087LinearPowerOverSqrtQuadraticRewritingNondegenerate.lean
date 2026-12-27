module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.QuadraticRadicands

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem quadratic_sqrt_factors {k z : ℂ} (hc : k.re < 0) (hi : k.im = 0)
    (h : z * (1 + k * z) ∈ Complex.slitPlane) :
    z ∈ Complex.slitPlane ∧ 1 + k * z ∈ Complex.slitPlane ∧
      ComplexFunctions.sqrt (z * (1 + k * z)) = ComplexFunctions.sqrt z * ComplexFunctions.sqrt (1 + k * z) := by
  have him : (1 + k * z).im = k.re * z.im := by simp [Complex.mul_im, hi]
  have hsign : z.im * (1 + k * z).im ≤ 0 := by
    rw [him, show z.im * (k.re * z.im) = k.re * z.im ^ 2 by ring]
    exact mul_nonpos_of_nonpos_of_nonneg hc.le (sq_nonneg _)
  have hs : z ∈ Complex.slitPlane ∧ 1 + k * z ∈ Complex.slitPlane := by
    by_cases hz : z.im = 0
    · have hw : (1 + k * z).im = 0 := by simp [him, hz]
      have hwr : (1 + k * z).re = 1 + k.re * z.re := by simp [Complex.mul_re, hi]
      simp only [Complex.mem_slitPlane_iff, Complex.mul_im, Complex.mul_re, hz, hw,
        mul_zero, zero_mul, add_zero, sub_zero, ne_eq, not_true_eq_false, or_false] at h ⊢
      have hzpos : 0 < z.re := by
        by_contra! hn
        have hwpos : 0 < (1 + k * z).re := by rw [hwr]; nlinarith [mul_nonneg_of_nonpos_of_nonpos hc.le hn]
        exact h.not_ge (mul_nonpos_of_nonpos_of_nonneg hn hwpos.le)
      exact ⟨hzpos, pos_of_mul_pos_right h hzpos.le⟩
    · exact ⟨Complex.mem_slitPlane_iff.2 (.inr hz), Complex.mem_slitPlane_iff.2 (.inr (by rw [him]; exact mul_ne_zero hc.ne hz))⟩
  have harg := arg_add_arg_mem_Ioo_of_im_mul_nonpos _ _ hs.1 hs.2 hsign
  exact ⟨hs.1, hs.2, Complex.mul_cpow ⟨harg.1, harg.2.le⟩ _⟩

/-- Exclude `b=0`, where the printed second factor divides by zero. -/
def rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewritingNondegenerate : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting with
    id := rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting.id ++ "Nondegenerate"
    conditions := rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting.conditions ++ [.ne (.var "b") (.int 0)] }

local notation "rule87" => rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewritingNondegenerate

/-- Instance: `b=2`, `c=-1`, `d=e=1`, `m=1/2`, at `x=1`. -/
theorem rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewritingNondegenerate_holds_complex :
    (rule87).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  have K := PowerDerivativeLaws.complex
  change ReductionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x"
    (rule87).conditions (rule87).body (rule87).result (rule87).integrals
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewritingNondegenerate,
    rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  obtain ⟨-, -, -, hc, hbq, hb⟩ := hcs
  have hbi : b.im = 0 := by obtain ⟨q, rfl⟩ := hbq; simp
  have hbr : (b.re : ℂ) = b := Complex.ext rfl (by simp [hbi])
  have hc0 : c.re < 0 := hc.2.2
  have hcr : (c.re : ℂ) = c := Complex.ext rfl (by simpa using hc.1.symm)
  have hbr0 : b.re ≠ 0 := fun h => hb (by rw [← hbr, h]; simp)
  let k : ℂ := c / b ^ 2
  have hk : k = ((c.re / b.re ^ 2 : ℝ) : ℂ) := by
    simp only [k, Complex.ofReal_div, Complex.ofReal_pow, hbr, hcr]
  have hki : k.im = 0 := by rw [hk, Complex.ofReal_im]
  have hkr : k.re < 0 := by
    rw [hk, Complex.ofReal_re]
    exact div_neg_of_neg_of_pos hc0 (sq_pos_of_ne_zero hbr0)
  have eq (x : ℂ) : 1 + c * b⁻¹ * x = 1 + k * (b * x) := by
    dsimp [k]
    field_simp [hb]
  have fac (x : ℂ) : b * x + c * x ^ 2 = b * x * (1 + c * b⁻¹ * x) := by
    field_simp [hb]
  obtain ⟨hD, hR, hS⟩ := hF
  have hP : ∀ᶠ x in 𝓝 t,
      b * x ∈ Complex.slitPlane ∧ 1 + c * b⁻¹ * x ∈ Complex.slitPlane ∧
      FieldInterpretation.complex.root (b * x + c * x ^ 2) 2 =
        FieldInterpretation.complex.root (b * x) 2 * FieldInterpretation.complex.root (1 + c * b⁻¹ * x) 2 := by
    filter_upwards [hR, hS] with x hr hs
    have hn : FieldInterpretation.complex.root (b * x + c * x ^ 2) 2 ≠ 0 := hs.elim id (K.ne_zero _ _)
    have h0 := InterpretationLaws.complex.ne_zero_of_root_ne_zero hr hn
    have hcut : b * x + c * x ^ 2 ∈ Complex.slitPlane := hr.2.resolve_right h0
    rw [fac x, eq x] at hcut
    rw [fac x, eq x]
    exact quadratic_sqrt_factors hkr hki hcut
  have defR (u : ℂ) (h : u ∈ Complex.slitPlane) : FieldInterpretation.complex.rootDefined u 2 :=
    ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl h⟩
  refine ⟨⟨hD, ⟨hP.mono fun x h => defR _ h.1, Or.inl hb,
    hP.mono fun x h => defR _ h.2.1⟩, hP.mono fun x h => .inl ⟨?_, ?_⟩⟩, fun Φ h => ?_⟩
  · exact InterpretationLaws.complex.root_ne_zero (defR _ h.1) (Complex.slitPlane_ne_zero h.1)
  · exact InterpretationLaws.complex.root_ne_zero (defR _ h.2.1) (Complex.slitPlane_ne_zero h.2.1)
  rwa [hP.self_of_nhds.2.2]

end OSR.Rubi
