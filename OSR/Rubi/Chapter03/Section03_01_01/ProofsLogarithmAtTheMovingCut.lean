module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_01.StatedRules001To006
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.FractionalPower.Toolkit
import OSR.Toolkit.LogarithmCutValues

@[expose] public noncomputable section

/-! # The exact cut of the primitive of a logarithmic monomial -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem hasStrictDerivAt_cpow_of_defined {x n : ℂ}
    (h : PowerExtension.complex.powDefined x n) :
    HasStrictDerivAt (fun w : ℂ => w ^ n) (n * x ^ (n - 1)) x := by
  rcases h with h | ⟨hx, k, rfl⟩
  · exact Complex.hasStrictDerivAt_cpow_const h
  · have e : (fun w : ℂ => w ^ (k : ℂ)) = fun w => w ^ k := by
      funext w; exact Complex.cpow_intCast w k
    rw [e, show (k : ℂ) - 1 = ((k - 1 : ℤ) : ℂ) by push_cast; ring, Complex.cpow_intCast]
    exact hasStrictDerivAt_zpow k x (Or.inl hx)

/-- At a defined source point, a nonstationary logarithm on the cut makes the written primitive discontinuous. -/
theorem Section03_01_01.not_continuousAt_log_monomial_primitive {c n t : ℂ}
    (hpow : PowerExtension.complex.powDefined t n) (hc : c ≠ 0) (hn : n ≠ 0)
    (hcut : c * t ^ n ∉ Complex.slitPlane) :
    ¬ ContinuousAt (fun x : ℂ => x * Complex.log (c * x ^ n) - n * x) t := by
  intro h
  have ht := PowerDerivativeLaws.complex.ne_zero _ _ hpow
  have hne : c * t ^ n ≠ 0 := mul_ne_zero hc (Complex.cpow_ne_zero_iff.mpr (Or.inl ht))
  let f := fun x : ℂ => c * x ^ n
  have hf : HasStrictDerivAt f (c * (n * t ^ (n - 1))) t :=
    (hasStrictDerivAt_cpow_of_defined hpow).const_mul c
  have hf' : c * (n * t ^ (n - 1)) ≠ 0 :=
    mul_ne_zero hc (mul_ne_zero hn (Complex.cpow_ne_zero_iff.mpr (Or.inl ht)))
  have hL : ContinuousAt (Complex.log ∘ f) t := by
    have h' := (h.add ((continuous_const (y := n)).mul continuous_id).continuousAt).div continuousAt_id ht
    refine h'.congr (Filter.Eventually.mono (isOpen_ne.mem_nhds ht) fun x hx => ?_)
    change (x * Complex.log (c * x ^ n) - n * x + n * x) / x = Complex.log (c * x ^ n)
    rw [sub_add_cancel, mul_comm, mul_div_cancel_right₀ _ hx]
  have hlog : ContinuousAt Complex.log (f t) := by
    rw [ContinuousAt, ← hf.map_nhds_eq hf', Filter.tendsto_map'_iff]
    exact hL
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hcut
  have hre : (f t).re < 0 := lt_of_le_of_ne hcut.1 fun he =>
    show False from (show f t ≠ 0 from hne) (Complex.ext (he.trans Complex.zero_re.symm) (hcut.2.trans Complex.zero_im.symm))
  exact OSR.CalculusAudit.not_continuousAt_log_of_neg_real hre hcut.2 hlog

/-- Wherever the source is defined, the written derivative works exactly at zero order or off the logarithm cut. -/
theorem Section03_01_01.hasDerivAt_log_monomial_primitive_iff {c n t : ℂ}
    (hpow : PowerExtension.complex.powDefined t n) (hc : c ≠ 0) :
    HasDerivAt (fun x : ℂ => x * Complex.log (c * x ^ n) - n * x)
      (Complex.log (c * t ^ n)) t ↔ n = 0 ∨ c * t ^ n ∈ Complex.slitPlane := by
  constructor
  · intro h
    by_contra! hbad
    exact (not_continuousAt_log_monomial_primitive hpow hc hbad.1 hbad.2) h.continuousAt
  · rintro (rfl | hs)
    · simpa using (hasDerivAt_id' t).mul_const (Complex.log c)
    · have ht := PowerDerivativeLaws.complex.ne_zero _ _ hpow
      have hz : t ^ n ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl ht)
      have hf := ((hasStrictDerivAt_cpow_of_defined hpow).const_mul c).hasDerivAt
      have hlog := (Complex.hasStrictDerivAt_log hs).hasDerivAt.comp t hf
      have h := ((hasDerivAt_id' t).mul hlog).sub ((hasDerivAt_id' t).const_mul n)
      have hpowshift : t ^ (n - 1) = t ^ n * t⁻¹ := by
        rw [sub_eq_add_neg, Complex.cpow_add _ _ ht, Complex.cpow_neg_one]
      have hval : 1 * Complex.log (c * t ^ n) + t * ((c * t ^ n)⁻¹ * (c * (n * t ^ (n - 1)))) - n * 1 = Complex.log (c * t ^ n) := by
        rw [hpowshift]
        field_simp
        ring
      convert h using 1
      · rfl
      · exact hval.symm


/-- At `c=n=1` and `x=-1`, the source has a principal logarithm, but the written result jumps. -/
theorem rubi03_01_01Rule001LogOfXPowerClosedForm_not_holds_complex :
    ¬ rubi03_01_01Rule001LogOfXPowerClosedForm.HoldsForAllExponents .complex := by
  intro h
  let r := rubi03_01_01Rule001LogOfXPowerClosedForm
  have hold := h
  let env : String → ℂ := fun _ => 1
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), HasValueOffCuts FieldInterpretation.complex
      PowerExtension.complex .complex r.varyingVariables (Function.update env r.x v) r.body := by
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    norm_num [r, rubi03_01_01Rule001LogOfXPowerClosedForm, logarithmOfCoefficientTimesXPower,
      Toolkit.productExpression, Toolkit.variableX, variableExpression, Toolkit.logarithmExpression,
      env, Function.update, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Expr.variesWith,
      Expr.varList, CalculusRule.varyingVariables, Complex.cpow_one, hv]
    exact ⟨Or.inr ⟨hv, 1, by norm_num⟩, by simpa [PowerExtension.complex, Complex.cpow_one] using hv⟩

  change r.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex _ _ r.body at hold
  unfold CalculusRule.HoldsOnDomain at hold
  simp only [show r.shape = .antideriv from rfl] at hold
  have hder := (hold env (by simp [r, rubi03_01_01Rule001LogOfXPowerClosedForm]) (-1) hF).2
  apply Section03_01_01.not_continuousAt_log_monomial_primitive (c := 1) (n := 1) (t := -1)
    (Or.inr ⟨by norm_num, 1, by norm_num⟩) one_ne_zero one_ne_zero
    (by norm_num [Complex.mem_slitPlane_iff])
  simpa [r, rubi03_01_01Rule001LogOfXPowerClosedForm, logarithmOfCoefficientTimesXPower,
    Toolkit.sumExpression, Toolkit.productExpression, Toolkit.variableX, variableExpression,
    Toolkit.logarithmExpression, env, Function.update, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complex, Complex.cpow_one, ← sub_eq_add_neg]
    using hder.continuousAt

end OSR.Rubi
