module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRules001To024
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.TwoIntegralExpansion
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.int 2)) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 13504
  description := "RUBI 4.5.1.4 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m:12" "4 Trig functions/4.5 Secant/4.5.1.4 (d tan)^n (a+b sec)^m.m#12"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents : rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate.Holds .real := by
  refine SymbolicDerivative.two_integral_expansion_holds_with_definedness rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate.body (rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate.integrals[0]!).2 (rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate.integrals[1]!).2 (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have guard0 := hcs (rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate.conditions[0]!) (by simp [rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate])
  norm_num [rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at guard0
  have guard1 := hcs (rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate.conditions[1]!) (by simp [rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate])
  norm_num [rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2, im] at guard1

  have h0 := hF.self_of_nhds
  norm_num [rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, i2, im] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · norm_num [Defined, eval, FieldInterpretation.real, im]; assumption
  · filter_upwards [hF] with w hw
    norm_num [rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, i2, im] at hw ⊢
    tauto
  · filter_upwards [hF] with w hw
    norm_num [rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate, Defined, eval, FieldInterpretation.real, RealFunctions.csc, one_div, i2, im] at hw ⊢
    repeat' casesm* _ ∧ _
    refine ⟨⟨by assumption,by assumption⟩,?_⟩
    have hs : Real.sin (env "c" + env "d"*w) ≠ 0 := by assumption
    have hd : env "a"+env "b"*(Real.sin (env "c"+env "d"*w))⁻¹ ≠ 0 := by assumption
    convert mul_ne_zero hd hs using 1
    field_simp
    ring
  · norm_num [rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate, eval, FieldInterpretation.real, RealFunctions.csc, i2, im]
    have hs : Real.sin (env "c"+env "d"*t) ≠ 0 := by assumption
    have hd : env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t) ≠ 0 := by assumption
    let S := Real.sin (env "c"+env "d"*t)
    change env "a"+env "b"*(1/S) ≠ 0 at hd
    have hrewrite : env "b"+env "a"*S=(env "a"+env "b"*(1/S))*S := by dsimp [S]; field_simp; ring
    have hu : env "b"+env "a"*S ≠ 0 := hrewrite ▸ mul_ne_zero hd hs
    generalize Real.sqrt (env "e"*Real.cot (env "c"+env "d"*t))=W
    simp only [show Real.sin (env "c"+env "d"*t) = S from rfl]
    have hh : S ≠ 0 := hs
    have hu' : env "a"*S+env "b" ≠ 0 := by rwa [add_comm]
    simp only [one_div] at hd
    field_simp [*]
    ring

end

section
open OSR OSR.Calculus

/-- `rubi4514r13` with the condition `b ≠ 0`. -/
def rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate : CalculusRule :=
  { rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansion with
    id := rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))),
    .gt (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int 0)] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.4 #13: splitting into two integrals. -/
theorem rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate.conditions
      rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate.body
        rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate.result
      rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate, rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := fc.cot_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn UnaryOperation.cot (c + d * x)) (m + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.fn UnaryOperation.cot (c + d * t)) (m + (-2)) = P.pow (e * I.fn UnaryOperation.cot (c + d * t))
    m / (e * I.fn UnaryOperation.cot (c + d * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 h2 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + (-2)) = W1 at *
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

theorem rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate_holds_real : rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate.HoldsForAllExponents
  .real :=
  rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate_holds_off_all_cuts : rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

theorem rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate_holds_complex : rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.conditions
      rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.body
      rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.result rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  have H4 := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have H6 : b + a * I.sin (c + d * x) ≠ 0 := fun h => H10 (by
    have hs := mul_inv_cancel₀ (L.fn.csc_ne_zero H9)
    rw [L.fn.sin_csc] at h
    rw [show a + b * I.fn .csc (c + d * x) = 0 by
      linear_combination I.fn .csc (c + d * x) * h - a * hs, mul_zero])
  have hn1 : I.root (e * I.fn .cot (c + d * x)) 2 ≠ 0 := fun h => H10 (by linear_combination (a + b * I.fn .csc (c + d * x)) * h)
  have hn2 := L.ne_zero_of_root_ne_zero H8 hn1
  have H2 : e ≠ 0 := fun h => hn2 (by rw [h, zero_mul])
  have hn3 : I.fn .cot (c + d * x) ≠ 0 := fun h => hn2 (by linear_combination e * h)
  have hn5 : e * I.fn .cot (c + d * x) ≠ 0 := by
    rw [show e * I.fn .cot (c + d * x) = I.fn .cot (c + d * x) * e by ring]
    exact mul_ne_zero (hn3) (H2)
  have hn7 : a * I.sin (c + d * x) + b ≠ 0 := fun h => H6 (by linear_combination h)
  have hn8 : I.root (e * I.fn .cot (c + d * x)) 2 * (b + a * I.sin (c + d * x)) ≠ 0 := by
    rw [show I.root (e * I.fn .cot (c + d * x)) 2 * (b + a * I.sin (c + d * x)) = I.root (e * I.fn .cot (c + d * x)) 2 * (a * I.sin (c + d * x) + b) by ring]
    exact mul_ne_zero ((L.root_ne_zero H8 hn5)) (hn7)
  refine ⟨⟨⟨⟨H7, H8⟩, (L.root_ne_zero H8 hn5)⟩, ⟨H7, H8⟩, hn8⟩, ⟨H4, H4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((b * I.fn .csc (c + d * x)) / (I.root (e * I.fn .cot (c + d * x)) 2 * (a + b * I.fn .csc (c + d * x)) * (a * I.sin (c + d * x) + b))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.fn.csc_ne_zero H9)
  have hx2 : I.root (e * I.fn .cot (c + d * x)) 2 ≠ 0 := (L.root_ne_zero H8 hn5)
  have hn9 : a + b * I.fn .csc (c + d * x) ≠ 0 := fun h => H10 (by linear_combination I.root (e * I.fn .cot (c + d * x)) 2 * h)
  have hn10 : a + b * I.fn .csc (c + d * x) ≠ 0 := fun h => hn9 (by linear_combination h)
  rw [show a * I.sin (c + d * x) + b = b + a * I.sin (c + d * x) by ring]
  generalize I.fn .cot (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize I.root (e * X1) 2 = X3 at *
  generalize I.fn .csc (c + d * x) = X4 at *
  generalize eD1 : b + a * X2 = D1 at *
  generalize eD2 : a + b * X4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion_holds_real : rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion_holds_complex : rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 300000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

theorem rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.body (rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.integrals[0]!).2 (rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.conditions[0]! ∈ rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion.conditions by simp [rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion, rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion])
  normalise [rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion, rubi04_05_01_04Rule014OneOverProductOfSqrtCotAndLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "e" * (Real.cot ((env "c" + (env "d" * w))))))
  solve_linear

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansion, rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_01_04Rule012SqrtCotOverLinearInCscExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansion_holds_complex : rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansion, rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansion_holds_real : rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate) rfl []
    (by simp [rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansion, rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate]) (by simp)
    rubi04_05_01_04Rule013CotPowerOverLinearInCscExpansionNondegenerate_holds_real.off_all_cuts_real
