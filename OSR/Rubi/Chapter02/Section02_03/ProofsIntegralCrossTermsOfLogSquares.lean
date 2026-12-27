module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Integral cross terms in squares of logarithms -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The square is split pointwise using principal logs; neither log is differentiated. -/
private theorem log_square_split {F u a b f : ℂ} (hF : F ≠ 0) (hu : u ≠ 0) :
    F ^ (f * (a + b * Complex.log u) ^ 2) =
      u ^ (2 * a * b * f * Complex.log F) *
      Complex.exp (Complex.log F * (a ^ 2 * f + b ^ 2 * f * Complex.log u ^ 2)) := by
  rw [Complex.cpow_def_of_ne_zero hF, Complex.cpow_def_of_ne_zero hu, ← Complex.exp_add]
  congr 1
  ring

/-- Integral cross coefficient; no cut of the logarithm argument is needed. -/
def rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut : CalculusRule :=
  { rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting with
    id := "integration.rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut"
    conditions := [.int (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F")))]
    offCutComplex := []
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F")))) (.app1 .exp (.app2 .mul (.app1 .ln (.var "F")) (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2))))))))] }

noncomputable def rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut.heads : List HeadSemantics := []

theorem rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut.heads rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut.heads], fun E _ => ?_⟩
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  simp [rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut, rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "n" = n at *
  obtain ⟨hL, k, hk⟩ := hcs
  replace hk := (I.toInt?_eq _ _).1 hk
  have hc := left_ne_zero_of_mul hF.self_of_nhds.1.2
  have hs := hF.mono fun v h =>
    (show P.pow F (f * (a + b * I.ln (c * P.pow (d + e * v) n)) ^ 2) =
      P.pow (c * P.pow (d + e * v) n) (2 * a * b * f * I.ln F) *
      I.exp (I.ln F * (a ^ 2 * f + b ^ 2 * f * I.ln (c * P.pow (d + e * v) n) ^ 2)) from
      log_square_split (a := a) (b := b) (f := f) (show F ≠ 0 from hL)
    (show c * P.pow (d + e * v) n ≠ 0 from h.1.2))
  have hu : ∀ v, P.powDefined (d + e * v) n → P.powDefined (d + e * v) (2 * a * b * f * n * I.ln F) ∧
      P.pow (c * P.pow (d + e * v) n) (2 * a * b * f * I.ln F) =
        P.pow c (2 * a * b * f * I.ln F) * P.pow (d + e * v) (2 * a * b * f * n * I.ln F) := fun v h => by
    have h1 := A.mul_int _ _ k h
    rw [show 2 * a * b * f * n * I.ln F = n * k by linear_combination n * hk, hk, K.pow_int, K.pow_int,
      h1.2, mul_zpow]
    exact ⟨h1.1, rfl⟩
  have hck : P.powDefined c (2 * a * b * f * I.ln F) := hk ▸ K.int_defined _ _ hc
  refine ⟨fun _ => P.pow c (2 * a * b * f * I.ln F), hasDerivAt_const _ _, ?_, ?_⟩
  · erw [hs.self_of_nhds, (hu t hF.self_of_nhds.1.1).2]
    ring
  · filter_upwards [hF] with v h1
    simp [hu v h1.1.1, h1.1.1, h1.1.2, hck, hL]
    exact ⟨(hu v h1.1.1).1, hck, rfl⟩

/-- Integral cross coefficient; no cut of the logarithm argument is needed. -/
def rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut : CalculusRule :=
  { rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting with
    id := "integration.rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "h"))) (.int 0),
    .int (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.app1 .ln (.var "F"))),
    .or (.int (.var "m")) (.gt (.app2 .mul (.var "h") (.pow (.var "e") (.int (-1)))) (.int 0)),
    .defined (.pow (.var "h") (.var "m")),
    .ne (.var "e") (.int 0)]
    offCutComplex := []
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "f")) (.var "n")) (.app1 .ln (.var "F"))))) (.app1 .exp (.app2 .mul (.app1 .ln (.var "F")) (.app2 .add (.app2 .mul (.pow (.var "a") (.int 2)) (.var "f")) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "f")) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))) (.int 2))))))))] }

noncomputable def rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut.heads : List HeadSemantics := []

theorem rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut.heads rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut.heads], fun E _ => ?_⟩
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hcs t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  simp [rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut, rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  obtain ⟨heg, ⟨hL, k, hk⟩, hm, hhm, he⟩ := hcs
  replace hk := (I.toInt?_eq _ _).1 hk
  have hh := K.ne_zero _ _ hhm
  have hc := left_ne_zero_of_mul hF.self_of_nhds.2.1.2
  have hs := hF.mono fun v h =>
    (show P.pow F (f * (a + b * I.ln (c * P.pow (d + e * v) n)) ^ 2) =
      P.pow (c * P.pow (d + e * v) n) (2 * a * b * f * I.ln F) *
      I.exp (I.ln F * (a ^ 2 * f + b ^ 2 * f * I.ln (c * P.pow (d + e * v) n) ^ 2)) from
      log_square_split (a := a) (b := b) (f := f) (show F ≠ 0 from hL)
    (show c * P.pow (d + e * v) n ≠ 0 from h.2.1.2))
  have hG : ∀ v, g + h * v = h * e⁻¹ * (d + e * v) := fun v => by
    field_simp
    linear_combination heg
  have hck : P.powDefined c (2 * a * b * f * I.ln F) := hk ▸ K.int_defined _ _ hc
  have hem : P.powDefined e m := by
    rcases hm with ⟨j, hj⟩ | ⟨-, hr⟩
    · exact (I.toInt?_eq _ _).1 hj ▸ K.int_defined _ _ he
    · have := powDefined_pos_mul_complex _ h m (inv_pos_complex _ hr) hhm
      rwa [show (h * e⁻¹)⁻¹ * h = e by field_simp] at this
  have hem0 := A.ne_zero _ _ hem
  have key : ∀ v, P.powDefined (g + h * v) m → P.powDefined (d + e * v) m ∧
      P.pow (g + h * v) m = P.pow h m * (P.pow e m)⁻¹ * P.pow (d + e * v) m := fun v hv => by
    have hv0 := K.ne_zero _ _ hv
    rcases hm with ⟨j, hj⟩ | ⟨-, hr⟩
    · have hj := (I.toInt?_eq _ _).1 hj
      subst hj
      have hu : d + e * v ≠ 0 := right_ne_zero_of_mul (hG v ▸ hv0)
      refine ⟨K.int_defined _ _ hu, ?_⟩
      rw [hG, K.pow_int, K.pow_int, K.pow_int, K.pow_int, mul_zpow, mul_zpow, inv_zpow]
    · have hr0 : h * e⁻¹ ≠ 0 := mul_ne_zero hh (inv_ne_zero he)
      have h1 := powDefined_pos_mul_complex _ _ m (inv_pos_complex _ hr) hv
      rw [hG, inv_mul_cancel_left₀ hr0] at h1
      have h2 := (A.mul_base _ _ m (.inr hr) (hG v ▸ hv) h1).2
      have h3 := (A.mul_base (h * e⁻¹) e m (.inr hr) (by rwa [inv_mul_cancel_right₀ he]) hem).2
      rw [inv_mul_cancel_right₀ he] at h3
      refine ⟨h1, ?_⟩
      rw [hG, h2, h3, mul_inv_cancel_right₀ hem0]
  have hu : ∀ v, P.powDefined (d + e * v) m → P.powDefined (d + e * v) n →
      P.powDefined (d + e * v) (m + 2 * a * b * f * n * I.ln F) ∧
      P.pow (c * P.pow (d + e * v) n) (2 * a * b * f * I.ln F) * P.pow (d + e * v) m =
        P.pow c (2 * a * b * f * I.ln F) *
          P.pow (d + e * v) (m + 2 * a * b * f * n * I.ln F) := fun v h1 h2 => by
    have h3 := A.pow_eq_pow_mul_pow_mul_zpow K 1 k 0 (m + 2 * a * b * f * n * I.ln F) h1 h2
      (by push_cast; linear_combination n * hk)
    refine ⟨h3.1, ?_⟩
    rw [h3.2, hk, K.pow_int, K.pow_int, mul_zpow, zpow_one, zpow_zero]
    ring
  refine ⟨fun _ => P.pow h m * P.pow c (2 * a * b * f * I.ln F) * (P.pow e m)⁻¹,
    hasDerivAt_const _ _, ?_, ?_⟩
  · have h0 := hF.self_of_nhds
    have h1 := key t h0.1
    erw [hs.self_of_nhds, h1.2]
    linear_combination P.pow h m * (P.pow e m)⁻¹ *
      I.exp (I.ln F * (a ^ 2 * f + b ^ 2 * f * I.ln (c * P.pow (d + e * t) n) ^ 2)) * (hu t h1.1 h0.2.1.1).2
  · filter_upwards [hF] with v h1
    simp [(hu v (key v h1.1).1 h1.2.1.1).1, h1.2.1.1, h1.2.1.2, hck, hL, hhm, hem, hem0]
    exact ⟨(hu v (key v h1.1).1 h1.2.1.1).1, ⟨hck, hem⟩, rfl⟩

open OSR.Calculus in
/-- `rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCutWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut.withConstantsOffCut with id := "integration.rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCutWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCutWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCutWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut.heads

theorem rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCutWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCutWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCutWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut.heads]) rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut_holds_off_all_cuts

def logSquareSample (s : String) : ℂ :=
  if s = "c" then -1 else if s = "F" then (Real.exp 1 : ℂ) else 1

private theorem log_square_sample_ln : Complex.log (Real.exp 1 : ℂ) = 1 := by
  rw [← Complex.ofReal_log (Real.exp_nonneg 1), Real.log_exp, Complex.ofReal_one]

private theorem log_square_sample_slit : (Real.exp 1 : ℂ) ∈ Complex.slitPlane :=
  .inl (by rw [Complex.ofReal_re]; exact Real.exp_pos 1)

private theorem log_square_sample_near : ∀ᶠ x : ℂ in 𝓝 1, 1 + x ∈ Complex.slitPlane := by
  have h : ∀ᶠ x : ℂ in 𝓝 1, 0 < x.re :=
    Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (by norm_num : 0 < (1 : ℂ).re))
  exact h.mono fun x hx => .inl (by simpa using add_pos zero_lt_one hx)

theorem rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut_instance :
    IntegralCutPointInstance rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting.offCutComplex[0]! logSquareSample 1 := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut, rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting]
    norm_num [logSquareSample, log_square_sample_ln, Real.exp_ne_zero]
    exact ⟨2, (intValue?_eq_some_iff _ _).2 (by
      rw [show Complex.exp 1 = (Real.exp 1 : ℂ) by simpa only [Complex.ofReal_one] using (Complex.ofReal_exp 1).symm, log_square_sample_ln]; norm_num)⟩
  · filter_upwards [log_square_sample_near] with x hx
    have hx0 := Complex.slitPlane_ne_zero hx
    change 0 < (1 + x).re ∨ (1 + x).im ≠ 0 at hx
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hx
    have hF := log_square_sample_slit
    simp only [Complex.mem_slitPlane_iff, Complex.ofReal_re, Complex.ofReal_im] at hF
    integral_cut_point_values [rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut, rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting]
    norm_num [logSquareSample, Real.exp_ne_zero]
    tauto
  · integral_cut_point_values [rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut, rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting]
    norm_num [logSquareSample]

theorem rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut_instance :
    IntegralCutPointInstance rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting.offCutComplex[0]! logSquareSample 1 := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut, rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting]
    norm_num [logSquareSample, log_square_sample_ln, Real.exp_ne_zero]
    exact ⟨2, (intValue?_eq_some_iff _ _).2 (by
      rw [show Complex.exp 1 = (Real.exp 1 : ℂ) by simpa only [Complex.ofReal_one] using (Complex.ofReal_exp 1).symm, log_square_sample_ln]; norm_num)⟩
  · filter_upwards [log_square_sample_near] with x hx
    have hx0 := Complex.slitPlane_ne_zero hx
    change 0 < (1 + x).re ∨ (1 + x).im ≠ 0 at hx
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hx
    have hF := log_square_sample_slit
    simp only [Complex.mem_slitPlane_iff, Complex.ofReal_re, Complex.ofReal_im] at hF
    integral_cut_point_values [rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut, rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting]
    norm_num [logSquareSample, Real.exp_ne_zero]
    tauto
  · integral_cut_point_values [rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut, rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting]
    norm_num [logSquareSample]

end OSR.Rubi
