module

public import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRefutationsAtProportionalLinearFactors

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
public import OSR.SymbolicDerivative.Laws
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01.Lemmas
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm_holds_real_integer_exponents : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.conditions rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.body rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.result
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real _ _ ?_
  intro env hcs t hF
  have hg := hcs (.ne Toolkit.bcMinusAd (.int 0)) (by simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm])
  norm_num [Condition.Holds, Toolkit.bcMinusAd, Defined, eval] at hg
  have h := hF.self_of_nhds
  norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, Defined, eval, Toolkit.toInt_real_neg_one] at h
  obtain ⟨ha, hc⟩ := h
  have logDef : ∀ x, FieldInterpretation.real.lnDefined x ↔ 0 < x := fun _ => Iff.rfl
  have logOk : ∀ x, DerivativeLaws.real.lnOk x ↔ 0 < x := fun _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, Toolkit.bcMinusAd, Toolkit.halfLogarithmOfSquare, IsDifferentiable, derivativeExpr, Defined, eval,
    Expr.varList, Toolkit.toInt_real_neg_one, logDef, logOk, mul_self_pos.mpr ha, mul_self_pos.mpr hc, hg]
  have balance : env "b" * (env "c" + env "d" * t) - (env "a" + env "b" * t) * env "d" =
      env "b" * env "c" - env "a" * env "d" := by ring
  generalize env "a" + env "b" * t = u at ha balance ⊢
  generalize env "c" + env "d" * t = v at hc balance ⊢
  generalize env "b" * env "c" - env "a" * env "d" = D at hg balance ⊢
  field_simp
  linear_combination -2 * balance

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm_not_holds_complex_integer_exponents : ¬ rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.Holds .complex := by
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.conditions rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.body rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.result
  intro h
  let env : String → ℂ := fun s => if s = "b" ∨ s = "c" then 1 else 0
  have hm : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp)
  have hc := h env (by simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm, Toolkit.bcMinusAd, Condition.Holds, Defined, eval, env]) Complex.I (by
    filter_upwards [eventually_ne_nhds Complex.I_ne_zero] with v hv
    norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, Defined, eval, env, hv, hm])
  apply Section01_01.complex_half_log_sq_not_continuousAt_I
  convert hc.2.continuousAt using 1
  funext v
  have log : FieldInterpretation.complex.ln = Complex.log := rfl
  norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm, Toolkit.linearExpression, Toolkit.bcMinusAd, Toolkit.halfLogarithmOfSquare, eval, env, hm, log]

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase.HoldsIn I := by
  show AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase.conditions rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase.body rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase.result
  refine antiderivative_holds_of_symbolic_derivative_on_open C _ _ ?_
  intro env hcs t hF
  have hg := hcs (.eq Toolkit.bcMinusAd (.int 0)) (by simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase])
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase])
  norm_num [Condition.Holds, Toolkit.bcMinusAd, Defined, eval] at hg hb
  have hm : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by simp)
  have h2 : I.toInt? (-2 : 𝕜) = some (-2) := (I.toInt?_eq _ _).mpr (by simp)
  have h := hF.self_of_nhds
  norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, Defined, eval, hm] at h
  obtain ⟨ha, hc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, IsDifferentiable, derivativeExpr, Defined, eval, Expr.varList, hm, h2, hb, hc]
  have balance : env "b" * (env "c" + env "d" * t) - (env "a" + env "b" * t) * env "d" =
      env "b" * env "c" - env "a" * env "d" := by ring
  generalize env "a" + env "b" * t = u at ha balance ⊢
  generalize env "c" + env "d" * t = v at hc balance ⊢
  rw [hg] at balance
  field_simp
  linear_combination balance

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase_holds_real_integer_exponents : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase.Holds .real :=
  rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase_holds_complex_integer_exponents : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase.Holds .complex :=
  rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase_holds_of_laws_integer_exponents DerivativeLaws.complex

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase.HoldsIn I := by
  show AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase.conditions rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase.body rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase.result
  refine antiderivative_holds_of_symbolic_derivative_on_open C _ _ ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase])
  have hd := hcs (.eq (.var "d") (.int 0)) (by simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hb hd
  have hm : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by simp)
  have h := hF.self_of_nhds
  norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, Defined, eval, hm, hb, hd] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, IsDifferentiable, derivativeExpr, Defined, eval, Expr.varList, hm, hb, hd, h]

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase_holds_real_integer_exponents : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase.Holds .real :=
  rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase_holds_complex_integer_exponents : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase.Holds .complex :=
  rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.2 #5: lowering `m` by 1. -/
theorem rubi01_01_01_02Rule006TwoLinearPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule006TwoLinearPowersReduction.conditions
      rubi01_01_01_02Rule006TwoLinearPowersReduction.body rubi01_01_01_02Rule006TwoLinearPowersReduction.result
      rubi01_01_01_02Rule006TwoLinearPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule006TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v)
    hba.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_01_02Rule006TwoLinearPowersReduction_holds_real : rubi01_01_01_02Rule006TwoLinearPowersReduction.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule006TwoLinearPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_01_02Rule006TwoLinearPowersReduction_holds_complex : rubi01_01_01_02Rule006TwoLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule006TwoLinearPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `rubi01_01_01_02Rule015OneOverTwoLinearsExpansion` for lines with different zeros. -/
def rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate : CalculusRule := {rubi01_01_01_02Rule015OneOverTwoLinearsExpansion with
  id := rubi01_01_01_02Rule015OneOverTwoLinearsExpansion.id ++ "Nondegenerate"
  conditions := rubi01_01_01_02Rule015OneOverTwoLinearsExpansion.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]}

/-- 1.1.1.2 #15: partial fractions. -/
theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate.conditions rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate.body
      rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate.result rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate, rubi01_01_01_02Rule015OneOverTwoLinearsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, hd⟩ := hcs
  have h (x : 𝕜) (hx : (¬a + b * x = 0 ∧ ¬c + d * x = 0) ∨
      P.powDefined ((a + b * x) * (c + d * x)) (-1)) : a + b * x ≠ 0 ∧ c + d * x ≠ 0 :=
    hx.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  refine ⟨⟨hF.mono fun x hx => Or.inl (h x hx).1, hF.mono fun x hx => Or.inl (h x hx).2⟩,
    fun Φ h1 h2 => ⟨Or.inl hd, ?_⟩⟩
  obtain ⟨h3, h4⟩ := h t hF.self_of_nhds
  refine ((h1.const_mul _).add (h2.const_mul _).neg).congr_deriv ?_
  generalize hu : a + b * t = u at *
  generalize hv : c + d * t = v at *
  generalize hw : b * c + -(a * d) = w at *
  field_simp
  subst hu hv hw
  ring

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate_holds_real : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate_holds_complex : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_02Rule008TwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule008TwoLinearPowersReduction.conditions rubi01_01_01_02Rule008TwoLinearPowersReduction.body rubi01_01_01_02Rule008TwoLinearPowersReduction.result rubi01_01_01_02Rule008TwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule008TwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule008TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) - 3 / 2 := by linear_combination hi1
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨H6, H7⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 - 1) H6 (by push_cast; ring)
  have hz1 : b ^ (k1 - 2) = b ^ k1
      * (b ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show -(b * c) / d + b * x = (-c + d * x) * (b / d) by (field_simp), h, zero_mul])
  have hz2 : (-c + d * x) ^ (k1 - 2) = (-c + d * x) ^ k1 * ((-c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz3 : d ^ (2 - k1) = (d ^ k1)⁻¹
      * d ^ 2 := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 2 (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (-(b * c) / d + b * x) ^ (k1 - 2) = b ^ k1 * (b ^ 2)⁻¹ * ((-c + d * x) ^ k1
      * ((-c + d * x) ^ 2)⁻¹) * ((d ^ k1)⁻¹ * d ^ 2) := by
    rw [show -(b * c) / d + b * x = b * (-c + d * x) * d ^ (-1 : ℤ) by (field_simp), mul_zpow,
        mul_zpow, ← zpow_mul d, show (-1 : ℤ) * (k1 - 2) = 2 - k1 by ring, hz1, hz2, hz3]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := -(b * c) / d + b * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (-(b
      * c) / d + b * x) 2 * (b ^ k1 * (b ^ 2)⁻¹ * ((-c + d * x) ^ k1 * ((-c + d * x) ^ 2)⁻¹)
      * ((d ^ k1)⁻¹ * d ^ 2))) (k1 - 2) H6
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ (k1 - 1) H7 (by push_cast; ring)
  have hz4 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz4
  have hp2 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) (k1 - 2) H7
      (by push_cast; ring) (by rw [hb2])
  have hz5 : b ^ (k1 - 1) = b ^ k1
      * b⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz6 : (-c + d * x) ^ (k1 - 1) = (-c + d * x) ^ k1 * (-c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz7 : d ^ (1 - k1) = (d ^ k1)⁻¹
      * d := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : (-(b * c) / d + b * x) ^ (k1 - 1) = b ^ k1 * b⁻¹ * ((-c + d * x) ^ k1 * (-c + d
      * x)⁻¹) * ((d ^ k1)⁻¹ * d) := by
    rw [show -(b * c) / d + b * x = b * (-c + d * x) * d ^ (-1 : ℤ) by (field_simp), mul_zpow,
        mul_zpow, ← zpow_mul d, show (-1 : ℤ) * (k1 - 1) = 1 - k1 by ring, hz5, hz6, hz7]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(b * c) / d + b
      * x) (e := (k1 : 𝕜) - 3 / 2 + 1) (r := I.root (-(b * c) / d + b * x) 2 * (b ^ k1 * b⁻¹
      * ((-c + d * x) ^ k1 * (-c + d * x)⁻¹) * ((d ^ k1)⁻¹
      * d))) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (by rw [hb3])
  have hz8 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz8
  have hp4 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by rw [hb4])
  have hp5 := L.pow_eq_of_half_integer_exponent (v := -(b * c) / d + b
      * x) (e := (k1 : 𝕜) - 3 / 2 + 1 + -1) (r := I.root (-(b * c) / d + b * x) 2 * (b ^ k1
      * (b ^ 2)⁻¹ * ((-c + d * x) ^ k1 * ((-c + d * x) ^ 2)⁻¹) * ((d ^ k1)⁻¹
      * d ^ 2))) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (by rw [hb1])
  have hp6 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1 + -1) (r := I.root (c + d
      * x) 2 * ((c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by rw [hb2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : 2 * (k1 : 𝕜) - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * (-(b * c) / d) * c * ((k1 : 𝕜) - 3 / 2 + 1) ≠ 0 := by
    rw [show 2 * (-(b * c) / d) * c * ((k1 : 𝕜) - 3 / 2 + 1) = ((-1) * b * (2 * (k1 : 𝕜) - 1)
        * c ^ 2) / (d) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn2))
        (pow_ne_zero _ H4)) (H5)
  refine ⟨⟨hp3.1, hp4.1⟩, ⟨⟨⟨hp3.1, hp4.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hn4 : -c + d * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : (k1 : 𝕜) - 3 / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) - 3 / 2 + 1 = (1 / 2) * (2 * (k1 : 𝕜) - 1) by (field_simp; ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  generalize I.root (-(b * c) / d + b * x) 2 = X1 at *
  generalize b ^ k1 = X2 at *
  generalize (-c + d * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize I.root (c + d * x) 2 = X5 at *
  generalize (c + d * x) ^ k1 = X6 at *
  generalize eD1 : -c + d * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : (k1 : 𝕜) - 3 / 2 + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_01_02Rule008TwoLinearPowersReduction_holds_real : rubi01_01_01_02Rule008TwoLinearPowersReduction.HoldsForAllExponents .real := rubi01_01_01_02Rule008TwoLinearPowersReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_02Rule008TwoLinearPowersReduction_holds_complex : rubi01_01_01_02Rule008TwoLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_01_02Rule008TwoLinearPowersReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
