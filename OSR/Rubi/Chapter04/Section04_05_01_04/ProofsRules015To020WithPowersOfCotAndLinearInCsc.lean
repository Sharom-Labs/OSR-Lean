module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRules001To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.Secant

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting_holds_real_integer_exponents : rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting.Holds .real := by
  apply Toolkit.reduction_holds_of_equal_integrand
  intro env h
  have circle := Real.sin_sq_add_cos_sq (env "c" + env "d" * env "x")
  have hn : Real.sin (env "c" + env "d" * env "x") ≠ 0 := by
    norm_num [rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting, Defined, eval, FieldInterpretation.real] at h
    tauto
  have ex : (Real.cot (env "c" + env "d" * env "x")) ^ 2 = -1 + ((Real.sin (env "c" + env "d" * env "x"))⁻¹)^2 := by
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hn]
    linear_combination circle
  norm_num [rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting, Defined, eval, FieldInterpretation.real, RealFunctions.csc, hn, ex] at h ⊢
  exact h

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting_holds_real_integer_exponents : rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand FieldInterpretation.real
  intro env guards w hw
  have gm := guards _ (show rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting.conditions[2]! ∈ rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting.conditions by simp [rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting])
  have gn := guards _ (show rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting.conditions[1]! ∈ rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting.conditions by simp [rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting])
  normalise [rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting,Condition.Holds, Defined, eval, FieldInterpretation.real] at gm gn
  obtain ⟨i,hi⟩ := gm
  obtain ⟨j,hj⟩ := gn
  have hsum : intValue? (env "m"+env "n" : ℝ) = some (i+j) := (intValue?_eq_some_iff _ _).mpr (by rw [(intValue?_eq_some_iff _ _).mp hi,(intValue?_eq_some_iff _ _).mp hj]; push_cast; rfl)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  normalise [rubi04_05_01_04Rule020CotPowerTimesPowerOfLinearInCscRewriting,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,hi,hj,hsum,im] at hw ⊢
  have hs : Real.sin (env "c"+env "d"*w) ≠ 0 := by tauto
  have snz := mul_ne_zero (zpow_ne_zero i hs) (zpow_ne_zero j hs)
  have factor (a b : ℝ) := Toolkit.add_mul_inv_eq_add_mul_div a b _ hs
  simp only [factor, div_ne_zero_iff,div_zpow,zpow_add₀ hs] at hw ⊢
  constructor
  · tauto
  · ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.4 #15: splitting into two integrals. -/
theorem rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion.conditions
      rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion.body rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion.result
      rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.cot_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn UnaryOperation.cot (c + d * x)) (m + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.fn UnaryOperation.cot (c + d * t)) (m + 2) = P.pow (e * I.fn UnaryOperation.cot (c + d * t)) m
    * (e * I.fn UnaryOperation.cot (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 h2 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 2) = W1 at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) m = W2 at *
  have hsc2 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  have hbb_e : e ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz4 : a + b * sn1⁻¹ = z4 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion_holds_real : rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion_holds_complex : rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule015CotPowerOverLinearInCscExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.5.1.4 #19: rewriting as the same integral. -/
theorem rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated.conditions
      rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated.body rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated.result
      rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated_holds_real : rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated_holds_complex : rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule019CotPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem Section04_05_01_04.real_cot_eq (u : ℝ) : FieldInterpretation.real.fn .cot u = Real.cot u := rfl

theorem Section04_05_01_04.real_csc_eq (u : ℝ) : FieldInterpretation.real.fn .csc u = 1 / Real.sin u := rfl

theorem Section04_05_01_04.real_cot_defined_iff (u : ℝ) : FieldInterpretation.real.fnDefined .cot u ↔ Real.sin u ≠ 0 := Iff.rfl

theorem Section04_05_01_04.real_csc_defined_iff (u : ℝ) : FieldInterpretation.real.fnDefined .csc u ↔ Real.sin u ≠ 0 := Iff.rfl

/-- 4.5.1.4 #17: `cot^m = (csc² - 1)^(m/2)` for `m/2` a positive integer. -/
theorem rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting_holds_real : rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting.conditions
    rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting.body rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting.result
      rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting.integrals
  intro env hcs t hF
  simp [rubi04_05_01_04Rule017CotPowerTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Section04_05_01_04.real_cot_eq,
    Section04_05_01_04.real_csc_eq, Section04_05_01_04.real_cot_defined_iff, Section04_05_01_04.real_csc_defined_iff] at *
  obtain ⟨-, ⟨k, hk⟩, -, -⟩ := hcs
  rw [FieldInterpretation.real.toInt?_eq] at hk
  obtain rfl : m = 2 * (k : ℝ) := by linarith
  obtain ⟨⟨hT, hCt⟩, hS, hA⟩ := hF
  have e : ∀ x, Real.sin x ≠ 0 → -1 + (1 / Real.sin x) ^ 2 = Real.cot x ^ 2 := fun x hx => by
    rw [Real.cot_eq_cos_div_sin, div_pow, div_pow, Real.cos_sq' x]
    field_simp
    ring
  have hG : ∀ᶠ x in 𝓝 t, -1 + (1 / Real.sin (c + d * x)) ^ 2 ≠ 0 := (hS.and hCt).mono fun x h => by
    rw [e _ h.1]
    exact pow_ne_zero 2 (Toolkit.base_ne_zero_of_pow_defined h.2)
  refine ⟨⟨⟨hS, hA⟩, hS, hG.mono fun x h => Or.inr ⟨h, k, by ring⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  rw [e _ hS.self_of_nhds, Section04.rpow_two_mul_intCast (Real.cot _), show 2 * (k : ℝ) * 2⁻¹ = k by ring]
  exact mul_comm _ _

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.4 #16: rewriting as another integral. -/
theorem rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting.conditions rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting.body
      rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting.result rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hn1 := hcs
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hbk := hb2.mono fun x h => cotd _ h
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  generalize P.pow (a + b * I.fn UnaryOperation.csc (c + d * t)) n = W
  have hsc := cscr (c + d * t) hb2.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz3 : a + b * cn = z3 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  clear hn1 hb30
  grind

theorem rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting_holds_real : rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting_holds_complex : rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule016CotSquaredTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem Section04_05_01_04.real_fn_cot_eq (u : ℝ) : FieldInterpretation.real.fn .cot u = Real.cot u := rfl

theorem Section04_05_01_04.real_fn_csc_eq (u : ℝ) : FieldInterpretation.real.fn .csc u = 1 / Real.sin u := rfl

theorem Section04_05_01_04.real_sec_eq (u : ℝ) : FieldInterpretation.real.fn .sec u = 1 / Real.cos u := rfl

theorem Section04_05_01_04.real_sec_defined_iff (u : ℝ) : FieldInterpretation.real.fnDefined .sec u ↔ Real.cos u ≠ 0 := Iff.rfl

theorem Section04_05_01_04.real_cot_defined_iff_duplicate (u : ℝ) : FieldInterpretation.real.fnDefined .cot u ↔ Real.sin u ≠ 0 := Iff.rfl

/-- 4.5.1.4 #18: `cot^(-2) = sec² - 1` where `cot ≠ 0`. -/
theorem rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting_holds_real : rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting.conditions rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting.body
      rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting.result rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting.integrals
  intro env hcs t hF
  simp [rubi04_05_01_04Rule018PowerOfLinearInCscOverCotSquaredRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Section04_05_01_04.real_fn_cot_eq, Section04_05_01_04.real_fn_csc_eq, Section04_05_01_04.real_cot_defined_iff_duplicate, Section04_05_01_04.real_sec_eq,
    Section04_05_01_04.real_sec_defined_iff] at *
  obtain ⟨-, -, -, -, rfl⟩ := hcs
  obtain ⟨⟨hS, hCt⟩, -, hA⟩ := hF
  have hC : ∀ᶠ x in 𝓝 t, Real.cos (c + d * x) ≠ 0 := (hS.and hCt).mono fun x h hc => by
    have := Toolkit.base_ne_zero_of_pow_defined h.2
    rw [Real.cot_eq_cos_div_sin, hc, zero_div] at this
    exact this rfl
  have e : ∀ x, Real.sin x ≠ 0 → Real.cos x ≠ 0 →
      -1 + (1 / Real.cos x) ^ 2 = Real.sin x ^ 2 / Real.cos x ^ 2 := fun x hs hc => by
    rw [Real.sin_sq]
    field_simp
    ring
  refine ⟨⟨⟨hS, hA⟩, hC, (hS.and hC).mono fun x h => Or.inr ⟨by
    rw [e _ h.1 h.2]
    exact div_ne_zero (pow_ne_zero 2 h.1) (pow_ne_zero 2 h.2), 1, by norm_num⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  have hs := hS.self_of_nhds
  have hc := hC.self_of_nhds
  rw [e _ hs hc, show -((-2 : ℝ) * 2⁻¹) = 1 by norm_num, Real.rpow_one,
    show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, Real.cot_eq_cos_div_sin]
  field_simp

end

end OSR.Rubi
