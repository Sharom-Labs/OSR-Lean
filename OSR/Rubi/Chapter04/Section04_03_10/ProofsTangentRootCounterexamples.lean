module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules001To024AndUnreleasedRule027
public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
import OSR.Heads.EllipticF
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.ErrorIntegrals

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem near_complex_tangent_root {a b e : ℂ} (hc : Complex.cos e ≠ 0)
    (hr : a+b*Complex.tan e ∈ Complex.slitPlane) :
    ∀ᶠ v in 𝓝 (0 : ℂ), Complex.cos (e+v) ≠ 0 ∧ a+b*Complex.tan (e+v) ∈ Complex.slitPlane := by
  have ce : ContinuousAt (fun v : ℂ => e+v) 0 := by fun_prop
  have cc := Complex.continuous_cos.continuousAt.comp ce
  have ct : ContinuousAt (fun v : ℂ => Complex.tan (e+v)) 0 := by
    simp only [Complex.tan]
    exact (Complex.continuous_sin.continuousAt.comp ce).div cc (by simpa using hc)
  exact (cc.eventually_ne (by simpa using hc)).and
    ((continuousAt_const.add (ct.const_mul b)).eventually (Complex.isOpen_slitPlane.mem_nhds (by simpa using hr)))

/-- With `a=-1, b=i, c=d=f=1, e=π/4, x=0`, the input root argument is `-1+i` but the
first result integral needs a square root of `a=-1`, on the cut. -/
theorem rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction_not_holds_off_all_cuts :
    ¬rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction.HoldsOffAllCuts .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then -1 else if s = "b" then Complex.I else
    if s = "e" then (Real.pi/4 : ℝ) else if s = "c" ∨ s = "d" ∨ s = "f" then 1 else 0
  have hc : ∀ c ∈ rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction.conditions, ConditionHoldsWithPowers
      FieldInterpretation.complex PowerExtension.complex env c := by
    norm_num [rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.complex, env, Complex.cpow_ofNat, mul_pow, Complex.I_sq]
  have ht : Complex.tan ((Real.pi / 4 : ℝ) : ℂ) = 1 := by rw [← Complex.ofReal_tan, Real.tan_pi_div_four, Complex.ofReal_one]
  have hc0 : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_cos, Complex.ofReal_ne_zero, Real.cos_pi_div_four]
    positivity
  have hr : (-1 : ℂ) + Complex.I * Complex.tan ((Real.pi / 4 : ℝ) : ℂ) ∈ Complex.slitPlane := by
    rw [ht]
    norm_num [Complex.mem_slitPlane_iff, Complex.add_im]
  have hNear := near_complex_tangent_root hc0 hr
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction.body := by
    filter_upwards [hNear] with v hv
    obtain ⟨hvC, hvR⟩ := hv
    simp [rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_two_complex, intValue?_neg_one_complex, ← Complex.ofReal_div, hvC, hvR, neg_mul]
  have hI := ((h env hc 0 hF).1 _ List.mem_cons_self).self_of_nhds
  norm_num [rubi04_03_10Rule021LinearTimesSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, Complex.mem_slitPlane_iff,
    Complex.I_sq, Function.update] at hI

/-- With `a=c=d=f=1, b=-2i, e=0, x=0`, the input root argument is `1` but the
first result integral needs a square root of `a−i*b=-1`, on the cut. -/
theorem rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction_not_holds_off_all_cuts :
    ¬CalculusRule.HoldsOffAllCutsWithHeads rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction.heads
      rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hi := imaginaryUnit_complex (l := rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction.heads) (by simp [rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction.heads]) hE
  have h := h.2 E hE
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then (-2*Complex.I) else
    if s = "c" ∨ s = "d" ∨ s = "f" then 1 else 0
  have hc : ∀ c ∈ rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c := by
    norm_num [rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.complexWithHeads, env, Complex.cpow_ofNat, mul_pow, Complex.I_sq, hi.1, hi.2]
  have hNear := near_complex_tangent_root (e := 0) (a := 1) (b := -2*Complex.I)
    (by simp) (by simp [Complex.mem_slitPlane_iff])
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction.body := by
    filter_upwards [hNear] with v hv
    obtain ⟨hvC, hvR⟩ := hv
    simp [rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_two_complex, intValue?_neg_one_complex, ← Complex.ofReal_div, hvC, hvR, neg_mul]
    exact ⟨by simpa using hvC, .inl (by simpa only [zero_add, neg_mul] using hvR)⟩
  have hI := ((h env hc 0 hF).1 _ List.mem_cons_self).self_of_nhds
  have hII : (2 : ℂ)*Complex.I*Complex.I = -2 := by linear_combination 2*Complex.I_sq
  norm_num [rubi04_03_10Rule022LinearTimesSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, Complex.mem_slitPlane_iff,
    Complex.I_sq, Function.update, hi.1, hi.2, ← mul_assoc, mul_comm Complex.I 2, hII] at hI

/-- With `a=c=d=f=1, b=-2i, e=0, x=0`, the input root argument is `1` but the
first result integral needs a square root of `a−i*b=-1`, on the cut. -/
theorem rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction_not_holds_off_all_cuts :
    ¬CalculusRule.HoldsOffAllCutsWithHeads rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction.heads
      rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hi := imaginaryUnit_complex (l := rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction.heads) (by simp [rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction.heads]) hE
  have h := h.2 E hE
  let env : String → ℂ := fun s => if s = "a" then 1 else if s = "b" then (-2*Complex.I) else
    if s = "c" ∨ s = "d" ∨ s = "f" then 1 else 0
  have hc : ∀ c ∈ rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c := by
    norm_num [rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.complexWithHeads, env, Complex.cpow_ofNat, mul_pow, Complex.I_sq, hi.1, hi.2]
  have hNear := near_complex_tangent_root (e := 0) (a := 1) (b := -2*Complex.I)
    (by simp) (by simp [Complex.mem_slitPlane_iff])
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction.body := by
    filter_upwards [hNear] with v hv
    obtain ⟨hvC, hvR⟩ := hv
    have hn : ComplexFunctions.sqrt (1 + -(2*Complex.I*Complex.tan v)) ≠ 0 :=
      OSR.Heads.sqrt_ne_zero_of_mem_slitPlane (by simpa only [zero_add, neg_mul] using hvR)
    simp [rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, env, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_two_complex, intValue?_neg_one_complex, ← Complex.ofReal_div, hvC, hvR, neg_mul]
    exact ⟨⟨by simpa using hvC, .inl (by simpa only [zero_add, neg_mul] using hvR)⟩, .inl hn⟩
  have hI := ((h env hc 0 hF).1 _ List.mem_cons_self).self_of_nhds
  have hII : (2 : ℂ)*Complex.I*Complex.I = -2 := by linear_combination 2*Complex.I_sq
  norm_num [rubi04_03_10Rule024LinearOverSqrtOfLinearInTanReduction, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    env, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, Complex.mem_slitPlane_iff,
    Complex.I_sq, Function.update, hi.1, hi.2, ← mul_assoc, mul_comm Complex.I 2, hII] at hI

end OSR.Rubi
