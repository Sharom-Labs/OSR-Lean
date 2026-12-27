module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_02Rule020XPowerOverTrinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.var "a") (.pow (.var "d") (.var "n"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.app2 .add (.var "b") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 11983
  description := "RUBI 1.2.3.2 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:16" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#16"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

theorem rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.conditions rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.body rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.result rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfInTrinomialSupport rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.result) (rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hrel
  have hn2 : FieldInterpretation.real.toInt? (env "n2") = some (2*n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [hrel,en]; push_cast; ring)
  have hx0 : FieldInterpretation.real.toInt? (env "m" + env "n") = some (m + n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em, en]; push_cast; ring)
  have hx1 : FieldInterpretation.real.toInt? ((2) * env "n") = some (2*n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; push_cast; ring)
  have hx2 : FieldInterpretation.real.toInt? (env "m" + (1)) = some (m + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; push_cast; ring)
  have hx3 : FieldInterpretation.real.toInt? ((env "m" + (1)) + (-1)) = some (m) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; ring)
  have guard2 := hcs (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at guard2
  have bound2 : (0) < n := by exact_mod_cast guard2
  have guard3 := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, em] at guard3
  have bound3 : m < (-1) := by exact_mod_cast guard3
  have guard4 := hcs (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at guard4
  have hdom := hF.self_of_nhds
  trinomialSimp [rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate, Defined, eval, hm, hn, hn2, hx0, hx1, hx2, hx3, Toolkit.real_zpow_two_mul] at hdom
  obtain ⟨⟨ha,hd⟩,hden⟩ := guard4
  have tne : t ≠ 0 := by exact (hdom.1 (by omega)).2
  have dtn := mul_ne_zero hd tne
  have dn := zpow_ne_zero n hd
  have Q : env "a" + env "b"*t^n + env "c"*(t^n)^2 ≠ 0 := by tauto
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [leftFactorOfRightSummandOrOneInTrinomialSupport, rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate, Defined, eval, hn, ha, hd, dn]
  · simp [leftSummandOrSelfInTrinomialSupport, rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate, IsDifferentiable, eval, Expr.varList, hx2, ha,hd,tne,hden]
  · simp [leftSummandOrSelfInTrinomialSupport, rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate, Defined, eval, hx2, ha,hd,tne,hden]
  · simp [rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate, IsDifferentiable, eval, Expr.varList, hx0, hn, hx1, Toolkit.real_zpow_two_mul, tne, hd, Q]
  · simp [rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate, Defined, eval, hx0, hn, hx1, Toolkit.real_zpow_two_mul, tne, hd, Q]
  · trinomialSimp [rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, derivativeExpr, hn,hm,hn2,hx0,hx1,hx2,hx3,Toolkit.real_zpow_two_mul]
    rw [zpow_add₀ dtn m n, mul_zpow (env "d") t n]
    generalize htn : t ^ n = T at Q ⊢
    generalize (env "d" * t) ^ m = P
    field_simp [ha, hd, hden, dn, Q]
    linear_combination P * mul_inv_cancel₀ Q

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_03_02Rule022XPowerOverTrinomialReduction
  _root_.OSR.Rubi.rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_03_02Rule020XPowerOverTrinomialReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.2 #16: raising the exponent of `d x` by `n`. -/
theorem rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.conditions
      rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.body
      rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.result rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, ⟨k, hk⟩, -, -, ⟨ha, hdd⟩, hm⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hT0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hT.self_of_nhds
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  refine ⟨⟨⟨hX.mono fun x h => K.shift_defined _ _ k h, hN⟩, ⟨hN, hN2⟩, hT⟩, fun Φ h1 =>
    ⟨⟨⟨hXi, Or.inl ⟨⟨ha, hdd⟩, hm⟩⟩, K.int_defined d k hd, Or.inl ⟨ha, ?_⟩⟩, ?_⟩⟩
  · rw [K.pow_int]
    exact zpow_ne_zero k hd
  refine (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul_const _).add
    (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_int _ _ k hX0]
  rw [hx2] at hT0 ⊢
  simp only [K.pow_int] at *
  rw [mul_zpow]
  have hD := zpow_ne_zero k hd
  generalize d ^ k = D at *
  generalize t ^ k = Y at *
  generalize P.pow (d * t) m = X
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  field_simp
  subst hz
  ring

theorem rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate_holds_real : rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate_holds_off_all_cuts : rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate_holds_complex : rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_02Rule020XPowerOverTrinomialReduction_holds_complex : rubi01_02_03_02Rule020XPowerOverTrinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction, rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_02Rule020XPowerOverTrinomialReduction_holds_real : rubi01_02_03_02Rule020XPowerOverTrinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction, rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_02Rule020XPowerOverTrinomialReduction_holds_real_integer_exponents : rubi01_02_03_02Rule020XPowerOverTrinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction, rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_02Rule020XPowerOverTrinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction.conditions rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction.body rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction.result rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, Ho1, ⟨k2, rfl⟩, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := d * x) (e := m + 1) (r := P.pow (d * x) m * (d * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp5 := L.shift (v := d * x) (e := m + 1 + -1) (r := P.pow (d * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (2 * k1 - 1) = (x ^ k1) ^ 2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜) + -1) (r := (x ^ k1) ^ 2 * x⁻¹) (2
      * k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz3)
  have hb1 : (d * x) ^ k1 = d ^ k1 * x ^ k1 := by
    rw [show d * x = d * x by ring, mul_zpow]
  have hp8 := L.shift (v := d * x) (e := m + (k1 : 𝕜)) (r := P.pow (d * x) m * (d ^ k1
      * x ^ k1)) 1 k1 H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H10 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp9 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜)) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  have hz4 : ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ (k2 + 1) = ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2 * ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1) (r := ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ^ k2
      * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a)) (k2 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring,
          hz4])
  have hp11 := L.pow_eq_of_zpow_eq (v := a + b * x ^ k1 + c
      * (x ^ k1) ^ 2) (e := (k2 : 𝕜) + 1 + -1) (r := ((x ^ k1) ^ 2 * c + x ^ k1
      * b + a) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * x ^ k1 + c * (x ^ k1) ^ 2 = ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) by ring, ])
  simp only [hp9.2, hp10.2, hp11.2]
  have hn2 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : a * d * (m + 1) ≠ 0 := by
    rw [show a * d * (m + 1) = a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn2)
  have hn4 : a * d ^ k1 * (m + 1) ≠ 0 := by
    rw [show a * d ^ k1 * (m + 1) = d ^ k1 * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H2)) (H3)) (hn2)
  refine ⟨⟨⟨hp8.1, hp1.1⟩, ⟨hp1.1, hp2.1⟩, hp9.1⟩, ⟨⟨⟨hp3.1, ⟨hp1.1, hp2.1⟩, hp10.1⟩, hn3⟩, hp4.1,
      hn4⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn5 : m + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k2 = X4 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction_holds_real : rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction_holds_complex : rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_02Rule019XPowerTimesTrinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
