module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules001To019WithPowersOfCsc
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules020To033OfLinearInCsc
public import OSR.Toolkit.IntegerExponents
public import OSR.Toolkit.ReductionFormula
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules034To046WithPowersOfLinearInCsc
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.CosecantReduction
import OSR.Toolkit.Secant
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_03_01Rule014CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule033CscCubedTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule007CscTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule022PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule026PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule034PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule043CscPowerTimesLinearInCscOverLinearInCscExpansionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule008CscTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule012CscTimesPowerOfLinearInCscTimesLinearInCscExpansion
  _root_.OSR.Rubi.rubi04_05_03_01Rule027PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_03_01Rule004CscTimesPowerOfLinearInCscTimesLinearInCscClosedForm
  _root_.OSR.Rubi.rubi04_05_03_01Rule015CscSquaredTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule029SquareOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule030PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule006CscTimesPowerOfLinearInCscTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule001TwoFactorsOfLinearInCscTimesCscPowerReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule023PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule039PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_03_01Rule002TwoFactorsOfLinearInCscTimesCscPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.3.1 #18: raising `n` by 1. -/
theorem rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.conditions
      rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.body
      rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.result rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3, hb4⟩, hb5⟩ := hF
  casesm* _ ∧ _
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hb40 (by ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (e + f * v)) hb2.self_of_nhds (((hcs').const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.csc (e + f * v)) hb4.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) m = V
  generalize P.pow (d * I.fn UnaryOperation.csc (e + f * t)) n = W4
  have hsc := cscr (e + f * t) hb1.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  have q1 : m * A * (a ^ 2 + -b ^ 2) = 0 := by
    simp only [mul_eq_zero]
    tauto
  have q2 : A * (m + n + 1) = 0 := by
    simp only [mul_eq_zero]
    tauto
  generalize hz2 : a + b * cn = z2 at *
  generalize hz4 : d * cn = z4 at *
  generalize hw1 : A * b + -(a * B) = w1 at *
  field_simp
  subst hw1 hz2 hz4
  grind

theorem rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_real : rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_off_all_cuts : rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.HoldsOffAllCuts .complex :=
  rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

theorem rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_complex : rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_off_all_cuts

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- `rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction` with the condition that it needs where a power with an integer exponent has its usual
value at base 0. -/
def rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate : CalculusRule :=
  { rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction with
    id := rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.id ++ "Nondegenerate"
    conditions := rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.conditions ++ [.ne (.var "d") (.int 0)] }

/-- 4.5.3.1 #18 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.conditions rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.body rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.result rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.integrals) :
    ReductionHolds I "x" (rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.conditions ++ [.ne (.var "d") (.int 0)]) rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.body rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.result
      rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = derivativeExpr, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have z0 := T.eventually_add_mul_csc_ne_zero a e (b := b) (by assumption) (f := f) (by assumption) t
  have z1 := T.eventually_csc_linear_ne_zero e (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0, z1]

theorem rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.Holds .real :=
  rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_real

theorem rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate_holds_complex_integer_exponents : rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.Holds .complex :=
  rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_off_all_cuts

theorem rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate_holds_real : rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction) rfl [] (by simp [rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_real.off_all_cuts_real

theorem rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate_holds_complex : rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction) rfl [] (by simp [rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_03_01Rule018PowerOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_off_all_cuts

end

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction.body)
      rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction.result rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n,
      env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, H2, Ho1, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨⟨H11, H12⟩, H13, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H14 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow (d * I.fn .csc
      (e + f * x)) n * (d * I.fn .csc (e + f * x))) 1 1 H14 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : n ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f * n * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show a * f * n * I.root (a + b * I.fn .csc (e + f * x)) 2 = a * f * n * I.root
        (a + b * I.fn .csc (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H5)) (hn1)) ((L.root_ne_zero H12 H10))
  have hn3 : 2 * a * d * n ≠ 0 := by
    rw [show 2 * a * d * n = 2 * a * d * n by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H6)) (hn1)
  refine ⟨⟨⟨H15, H12⟩, H15, hp2.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H9)), H15, H14⟩, ⟨H15, H12⟩,
      hn2⟩, hn3⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H9)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H15 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H15 rfl, fun _ => H10⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(A * P.pow (d * I.fn .csc (e + f * x)) n * b ^ 2 *
      (2 * a * n + 2 * a + 2 * b * I.fn .csc (e + f * x) * n + b * I.fn .csc (e + f * x)))) /
      (2 * a * n * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H9)) ?_
  have hs1 := L.root_sq _ H12
  refine eq_of_eq_add_mul_sub ((-(A * P.pow (d * I.fn .csc (e + f * x)) n *
      (2 * a * n - 2 * b * I.fn .csc (e + f * x) * n - b * I.fn .csc (e + f * x)))) /
      (2 * a * n * I.root (a + b * I.fn .csc (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-(A * P.pow (d * I.fn .csc (e + f * x)) n *
      (2 * a * n + 2 * b * I.fn .csc (e + f * x) * n - b * I.fn .csc (e + f * x)))) /
      (2 * a * n * I.root (a + b * I.fn .csc (e + f * x)) 2 * (a + b * I.fn .csc
      (e + f * x)))) hq1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H9)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H12 H10)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction.heads rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))⟩,
    ((rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction.heads rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))⟩,
    ((rubi04_05_03_01Rule020SqrtOfLinearInCscTimesCscPowerTimesLinearInCscReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

end OSR.Rubi
