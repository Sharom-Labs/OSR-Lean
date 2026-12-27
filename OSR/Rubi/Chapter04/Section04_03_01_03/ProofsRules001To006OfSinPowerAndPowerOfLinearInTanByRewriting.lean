module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_03.StatedRules001To006
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Sine
import OSR.Toolkit.Tangent
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.Section04_03_09.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem Section04_03_01_03.zpow_sub_mul_zpow_of_eq_mul {K : Type} [Field K] (w y z s : K) (n m : ℤ)
    (hs : s ≠ 0) (hy : y = z*s) :
    s^(m-n)*w*y^n = s^m*w*z^n := by
  rw [hy, mul_zpow, zpow_sub₀ hs]
  field_simp [zpow_ne_zero n hs]

theorem rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting_holds_real_integer_exponents : rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting.Holds .real := by
  apply Section04.rewriting_holds_of_pointwise_eq
  intro env guards t h
  norm_num [rubi04_03_01_03Rule003SinPowerTimesPowerOfLinearInTanRewriting, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at h ⊢
  obtain ⟨weight,hs,k,hk,hz⟩ := h
  have prod : env "a" * Real.cos (env "e" + env "f" * t) + env "b" * Real.sin (env "e" + env "f" * t) = (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) * Real.cos (env "e" + env "f" * t) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hs]
  have hn := Section04.ne_zero_of_neg_exponent_of_eq_mul hs prod hz
  refine ⟨⟨⟨weight,⟨k,hk,hn⟩⟩,⟨k,hk,fun _ => hs⟩,?_⟩,?_⟩
  · simpa [hk] using zpow_ne_zero k hs
  · simp only [hk]
    exact Section04.mul_zpow_div_zpow_of_eq_mul _ _ _ _ k hs prod

theorem rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting_holds_real_integer_exponents : rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting.Holds .real := by
  apply Section04.rewriting_holds_of_pointwise_eq
  intro env guards t h
  norm_num [rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at h ⊢
  obtain ⟨⟨⟨m,hm,_⟩,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "a" * Real.cos (env "e" + env "f" * t) + env "b" * Real.sin (env "e" + env "f" * t) = (env "a" + env "b" * Real.tan (env "e" + env "f" * t)) * Real.cos (env "e" + env "f" * t) := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hs]
  have hn := Section04.ne_zero_of_neg_exponent_of_eq_mul hs prod hz
  have hmk : intValue? (env "m" + -env "n") = some (m-k) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hm,(intValue?_eq_some_iff _ _).1 hk]; push_cast; ring)
  refine ⟨⟨⟨⟨m-k,hmk,fun _ => hs⟩,weight⟩,⟨k,hk,hn⟩⟩,?_⟩
  simp only [hmk,hm,hk]
  exact Section04_03_01_03.zpow_sub_mul_zpow_of_eq_mul _ _ _ _ k m hs prod

theorem rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting_holds_complex_integer_exponents : rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting.Holds .complex := by
  apply Section04.rewriting_holds_of_pointwise_eq
  intro env guards t h
  norm_num [rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting, Defined, eval, FieldInterpretation.complex, RealFunctions.csc] at h ⊢
  obtain ⟨⟨⟨m,hm,_⟩,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "a" * Complex.cos (env "e" + env "f" * t) + env "b" * Complex.sin (env "e" + env "f" * t) = (env "a" + env "b" * Complex.tan (env "e" + env "f" * t)) * Complex.cos (env "e" + env "f" * t) := by
    rw [Complex.tan_eq_sin_div_cos]
    field_simp [hs]
  have hn := Section04.ne_zero_of_neg_exponent_of_eq_mul hs prod hz
  have hmk : intValue? (env "m" + -env "n") = some (m-k) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hm,(intValue?_eq_some_iff _ _).1 hk]; push_cast; ring)
  refine ⟨⟨⟨⟨m-k,hmk,fun _ => hs⟩,weight⟩,⟨k,hk,hn⟩⟩,?_⟩
  simp only [hmk,hm,hk]
  exact Section04_03_01_03.zpow_sub_mul_zpow_of_eq_mul _ _ _ _ k m hs prod

theorem rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting_holds_real_integer_exponents : rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting.Holds .real := by
  apply Section04.rewriting_holds_of_pointwise_eq
  intro env guards t h
  norm_num [rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at h ⊢
  obtain ⟨⟨⟨m,hm,_⟩,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "a" * Real.sin (env "e" + env "f" * t) + env "b" * Real.cos (env "e" + env "f" * t) = (env "a" + env "b" * Real.cot (env "e" + env "f" * t)) * Real.sin (env "e" + env "f" * t) := by
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hs]
  have hn := Section04.ne_zero_of_neg_exponent_of_eq_mul hs prod hz
  have hmk : intValue? (env "m" + -env "n") = some (m-k) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hm,(intValue?_eq_some_iff _ _).1 hk]; push_cast; ring)
  refine ⟨⟨⟨⟨m-k,hmk,fun _ => hs⟩,weight⟩,⟨k,hk,hn⟩⟩,?_⟩
  simp only [hmk,hm,hk]
  exact Section04_03_01_03.zpow_sub_mul_zpow_of_eq_mul _ _ _ _ k m hs prod

theorem rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting_holds_complex_integer_exponents : rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting.Holds .complex := by
  apply Section04.rewriting_holds_of_pointwise_eq
  intro env guards t h
  norm_num [rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting, Defined, eval, FieldInterpretation.complex, RealFunctions.csc] at h ⊢
  obtain ⟨⟨⟨m,hm,_⟩,weight⟩,hs,k,hk,hz⟩ := h
  have prod : env "a" * Complex.sin (env "e" + env "f" * t) + env "b" * Complex.cos (env "e" + env "f" * t) = (env "a" + env "b" * Complex.cot (env "e" + env "f" * t)) * Complex.sin (env "e" + env "f" * t) := by
    rw [Complex.cot_eq_cos_div_sin]
    field_simp [hs]
  have hn := Section04.ne_zero_of_neg_exponent_of_eq_mul hs prod hz
  have hmk : intValue? (env "m" + -env "n") = some (m-k) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hm,(intValue?_eq_some_iff _ _).1 hk]; push_cast; ring)
  refine ⟨⟨⟨⟨m-k,hmk,fun _ => hs⟩,weight⟩,⟨k,hk,hn⟩⟩,?_⟩
  simp only [hmk,hm,hk]
  exact Section04_03_01_03.zpow_sub_mul_zpow_of_eq_mul _ _ _ _ k m hs prod

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.1.3 #2: rewriting as the same integral. -/
theorem rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluated.conditions
      rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluated.body rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluated.result
      rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluated_holds_real : rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluated_holds_complex : rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_03Rule002SinPowerTimesPowerOfLinearInTanUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem Section04_03_01_03.real_sin_ne_zero_of_cot_defined (z : ℝ) (h : FieldInterpretation.real.fnDefined .cot z) : FieldInterpretation.real.sin z ≠ 0 := h

theorem Section04_03_01_03.complex_sin_ne_zero_of_cot_defined (z : ℂ) (h : FieldInterpretation.complex.fnDefined .cot z) : FieldInterpretation.complex.sin z
  ≠ 0 := h

/-- 4.3.1.3 #5: rewriting as another integral. -/
theorem rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting.conditions rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting.body
      rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting.result rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env
    "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := hb3.mono fun x h => tri.2.2.2.2 _ h
  have e1 (z : 𝕜) (h : I.cos z ≠ 0) :
      a + b * I.tan z = (a * I.cos z + b * I.sin z) * (I.cos z)⁻¹ := by
    rw [tri.1]
    field_simp
  refine ⟨⟨⟨hb1.mono fun x h => by simpa using K.defined_add_int (-k) h, hb2⟩,
    (hb4.and hc).mono fun x h => K.int_defined _ k
      (left_ne_zero_of_mul (e1 _ h.2 ▸ K.ne_zero _ _ h.1))⟩, fun Φ h1 => ?_⟩
  refine h1.congr_deriv ?_
  have hc0 := hc.self_of_nhds
  have h3 := zpow_ne_zero k hc0
  rw [e1 _ hc0, K.pow_eq_pow_mul_zpow (p := m) (-k) hc0 (by push_cast; ring)]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_neg]
  ring

theorem rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting_holds_real : rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting.HoldsForAllExponents .real :=
  rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_quotients

theorem rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting_holds_complex : rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_03Rule005CosPowerTimesSinPowerTimesPowerOfLinearInTanRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_quotients

/-- 4.3.1.3 #6: rewriting as another integral. -/
theorem rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹)
    (cotne : ∀ z, I.fnDefined .cot z → I.sin z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting.conditions rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting.body
      rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting.result rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env
    "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb3.mono fun x h => cotne _ h
  have e1 (z : 𝕜) (h : I.sin z ≠ 0) :
      a + b * I.fn .cot z = (a * I.sin z + b * I.cos z) * (I.sin z)⁻¹ := by
    rw [cot]
    field_simp
  refine ⟨⟨⟨hb1.mono fun x h => by simpa using K.defined_add_int (-k) h, hb2⟩,
    (hb4.and hc).mono fun x h => K.int_defined _ k
      (left_ne_zero_of_mul (e1 _ h.2 ▸ K.ne_zero _ _ h.1))⟩, fun Φ h1 => ?_⟩
  refine h1.congr_deriv ?_
  have hc0 := hc.self_of_nhds
  have h3 := zpow_ne_zero k hc0
  rw [e1 _ hc0, K.pow_eq_pow_mul_zpow (p := m) (-k) hc0 (by push_cast; ring)]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_neg]
  ring

theorem rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting_holds_real : rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting.HoldsForAllExponents .real :=
  rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_eq_cos_mul_inv_sin Section04_03_01_03.real_sin_ne_zero_of_cot_defined

theorem rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting_holds_complex : rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_03Rule006SinPowerTimesCosPowerTimesPowerOfLinearInCotRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_eq_cos_mul_inv_sin Section04_03_01_03.complex_sin_ne_zero_of_cot_defined

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_01_03Rule001SinPowerTimesPowerOfLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_01_03Rule001SinPowerTimesPowerOfLinearInTanSubstitution.x rubi04_03_01_03Rule001SinPowerTimesPowerOfLinearInTanSubstitution.conditions rubi04_03_01_03Rule001SinPowerTimesPowerOfLinearInTanSubstitution.body rubi04_03_01_03Rule001SinPowerTimesPowerOfLinearInTanSubstitution.result
      rubi04_03_01_03Rule001SinPowerTimesPowerOfLinearInTanSubstitution.integrals rubi04_03_01_03Rule001SinPowerTimesPowerOfLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have h0b : env "b" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.var (m := "b") (by decide) (by decide)) (.inv K (.var (m
      := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "b") (by decide) (by decide)) h0b _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, hcos, 1, env "b", I.tan u, one_ne_zero, h0b, (A.tan_eq u ▸ mul_ne_zero hsin
      (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "b" * I.tan u) (env "b" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "b" * I.tan u) "x" = env "b" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "b") (.app1 .tan (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "b" * I.tan u := congrArg (fun w => env
      "b" * I.tan w) hφ
    have fx : Function.update env "x" (env "b" * I.tan u) "x" = N.monomial 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb, ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "b" ^ 2 + (env "b" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.of_equalValues (.pow (.app2 _ (S.var
      (by decide)) (.expression_to_variable (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.pow K (.var fx)
      (S.hasIntegerValue_variable (m := "m") hm (by decide)))) (.pow K (.pow K (.add_square_var K hy (S.square (m :=
      "b") K (by decide)) q1) (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring))
      (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_01_03Rule001SinPowerTimesPowerOfLinearInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_01_03Rule001SinPowerTimesPowerOfLinearInTanSubstitution .real :=
  rubi04_03_01_03Rule001SinPowerTimesPowerOfLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_01_03Rule001SinPowerTimesPowerOfLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_01_03Rule001SinPowerTimesPowerOfLinearInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_03Rule001SinPowerTimesPowerOfLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi
