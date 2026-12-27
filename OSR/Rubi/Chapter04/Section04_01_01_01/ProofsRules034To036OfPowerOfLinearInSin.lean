module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.Secant
import OSR.Toolkit.Sine
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting_holds_real_integer_exponents : rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting.Holds .real := by
  apply Toolkit.reduction_holds_of_equal_integrand
  intro env h
  have dbl : 2 * env "c" + 2 * env "d" * env "x" = 2 * (env "c" + env "d" * env "x") := by ring
  have base : env "a" + env "b" * Real.sin (2 * env "c" + 2 * env "d" * env "x") * (1/2:ℝ) =
      env "a" + env "b" * Real.sin (env "c" + env "d"*env "x") * Real.cos (env "c" + env "d"*env "x") := by
    rw [dbl, Real.sin_two_mul]
    ring
  norm_num [rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting, Defined, eval, FieldInterpretation.real] at h ⊢
  rw [base]
  exact ⟨h,rfl⟩

theorem rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting_holds_complex_integer_exponents : rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting.Holds .complex := by
  apply Toolkit.reduction_holds_of_equal_integrand
  intro env h
  have dbl : 2 * env "c" + 2 * env "d" * env "x" = 2 * (env "c" + env "d" * env "x") := by ring
  have base : env "a" + env "b" * Complex.sin (2 * env "c" + 2 * env "d" * env "x") * (1/2:ℂ) =
      env "a" + env "b" * Complex.sin (env "c" + env "d"*env "x") * Complex.cos (env "c" + env "d"*env "x") := by
    rw [dbl, Complex.sin_two_mul]
    ring
  norm_num [rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting, Defined, eval, FieldInterpretation.complex] at h ⊢
  rw [base]
  exact ⟨h,rfl⟩

end

section
open OSR OSR.Calculus

def rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate : CalculusRule := { rubi04_01_01_01Rule034PowerOfLinearInSinReduction with
  id := rubi04_01_01_01Rule034PowerOfLinearInSinReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi04_01_01_01Rule034PowerOfLinearInSinReduction,rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound := gs _ (show rubi04_01_01_01Rule034PowerOfLinearInSinReduction.conditions[1]! ∈ rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule034PowerOfLinearInSinReduction,rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_01_01Rule034PowerOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,en] at bound
  have hk : k < -1 := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule034PowerOfLinearInSinReduction,rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate])
  norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real] at hd
  have hk1 : intValue? (env "n"+(1:ℝ)) = some (k+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(2:ℝ)) = some (k+(2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have rel := gs _ (show rubi04_01_01_01Rule034PowerOfLinearInSinReduction.conditions[0]! ∈ rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule034PowerOfLinearInSinReduction,rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_01_01Rule034PowerOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at rel
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_01_01Rule034PowerOfLinearInSinReduction.body) :
      k<0 → (env "a" + env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rubi04_01_01_01Rule034PowerOfLinearInSinReduction,rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact fun h => src h
  have kn : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show k+1 ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_01_01Rule034PowerOfLinearInSinReduction,rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule034PowerOfLinearInSinReduction,rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule034PowerOfLinearInSinReduction,rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_01_01Rule034PowerOfLinearInSinReduction.integrals[0]! ∈ rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate.integrals by simp [rubi04_01_01_01Rule034PowerOfLinearInSinReduction,rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate])
    norm_num [rubi04_01_01_01Rule034PowerOfLinearInSinReduction,rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have u := u.const_add (env "a")
    have powU := (hasDerivAt_zpow (k+1) (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) (Or.inl (point t source.self_of_nhds (by omega)))).comp t u
    have explicit := (((co.const_mul (-(env "b"))).mul powU).mul_const ((env "d"*(env "n"+1)*(env "a"^2+ -(env "b"^2)))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n"+1)*(env "a"^2+ -(env "b"^2)))⁻¹))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have nz := point t source.self_of_nhds (by omega)
      have step1 := Toolkit.zpow_succ_eq_mul (env "a" + env "b" * Real.sin (env "c" + env "d"*t)) k (fun _ => nz)
      simp only [add_sub_cancel_right,step1]
      push_cast
      rw [←en]
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.real_sin_one_pos _root_.OSR.Toolkit.sqrt_sin_one_ne_zero _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.real_cos_one_pos _root_.OSR.Toolkit.sqrt_pi_div_six_mul_cot_one_ne_zero
open OSR OSR.Calculus Filter Topology
set_option maxErrors 400
local macro "finish_source" : tactic =>
  `(tactic| first
    | assumption
    | positivity
    | (apply (Real.sqrt_pos.mpr _).ne'; first | positivity | linarith)
    | linarith [_root_.OSR.Toolkit.real_sin_one_pos,_root_.OSR.Toolkit.real_cos_one_pos,Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)]
    | nlinarith)
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, neg_div, neg_neg, div_neg] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> finish_source))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_01Rule019PowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule026PowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule003SinPowerReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule004SinPowerReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule034PowerOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_01_01_01.real_sin_two_mul (z : ℝ) : FieldInterpretation.real.sin (2 * z) =
    2 * FieldInterpretation.real.sin z * FieldInterpretation.real.cos z := Real.sin_two_mul z

theorem Section04_01_01_01.complex_sin_two_mul (z : ℂ) : FieldInterpretation.complex.sin (2 * z) =
    2 * FieldInterpretation.complex.sin z * FieldInterpretation.complex.cos z := Complex.sin_two_mul z

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_01Rule019PowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule026PowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule003SinPowerReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule004SinPowerReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule034PowerOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.1 #34: raising `n` by 1. -/
theorem rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate.body
      rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate.result rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hl1, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (c + d * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  clear hn1 hn2 hg1 hb10 hl1
  grind

theorem rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts

/-- 4.1.1.1 #36: rewriting as another integral. -/
theorem rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (double : ∀ z, I.sin (2 * z) = 2 * I.sin z * I.cos z) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting.conditions rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting.body
      rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting.result rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting.integrals := by
  intro env _ t hF
  simp [rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_neg_one] at *
  have e1 (v : 𝕜) : a + b * I.sin (2 * c + 2 * d * v) * 2⁻¹ =
      a + b * I.sin (c + d * v) * I.cos (c + d * v) := by
    rw [show 2 * c + 2 * d * v = 2 * (c + d * v) by ring, double]
    field_simp
  simp only [e1]
  exact ⟨hF, fun Φ h1 => h1⟩

theorem rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting_holds_real : rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_01_01_01.real_sin_two_mul

theorem rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting_holds_complex : rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_01Rule036PowerOfLinearInProductOfSinAndCosRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_01_01_01.complex_sin_two_mul

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_01_01Rule035PowerOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule035PowerOfLinearInSinSubstitution.heads rubi04_01_01_01Rule035PowerOfLinearInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule035PowerOfLinearInSinSubstitution.heads], fun E _ => real_trig_substitution_holds_away_from_zeros_withHeadInterpretation (a := "c") (b := "d") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hd₀ : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "d") (H₀ _ (List.mem_of_getElem? (i := 4)
      rfl))
    refine ⟨hd₀, fun σ => (env "d")⁻¹ * σ, fun v => Real.sin (env "c" + env "d" * v), fun v hc hF =>
      ?_⟩
    dsimp only [rubi04_01_01_01Rule035PowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "c" + env "d" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "c") (env "d") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "c" + env "d" * v) * env "d" ≠ 0 := mul_ne_zero hc hd₀
    obtain ⟨u₁, u₂, u₃⟩ := RealRule.one_add_sin_pos_and_one_sub_sin_pos hc hsc
    have r := RealRule.sqrt_mul_sqrt_eq_abs u₁ u₃
    have r₀ : √(1 + Real.sin (env "c" + env "d" * v)) * √(1 + -1 * Real.sin (env "c" + env "d" * v))
      ≠ 0 := r ▸ hc'.ne'
    rw [s₀, r]
    refine ⟨fun E hE hx => ?_, ⟨hF, by
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity⟩, _, hD, hf₁, ?_⟩
    · rw [hx, hE "c" (by decide) (by decide), hE "d" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [mul_assoc (env "d"), r]
      generalize |Real.cos (env "c" + env "d" * v)| = A at *
      rw [s₁]
      field_simp
    · skip
      generalize (env "a" + env "b" * Real.sin (env "c" + env "d" * v)) ^ env "n" = T at *
      generalize |Real.cos (env "c" + env "d" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -T * s₂⟩

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_01Rule034PowerOfLinearInSinReduction_holds_complex : rubi04_01_01_01Rule034PowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule034PowerOfLinearInSinReduction, rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_01_01Rule034PowerOfLinearInSinReduction_holds_real : rubi04_01_01_01Rule034PowerOfLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule034PowerOfLinearInSinReduction, rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_01_01Rule034PowerOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_01_01Rule034PowerOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule034PowerOfLinearInSinReduction, rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate_holds_real_integer_exponents
