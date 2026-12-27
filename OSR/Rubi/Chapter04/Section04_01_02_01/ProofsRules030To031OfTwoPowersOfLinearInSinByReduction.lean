module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
public import OSR.Toolkit.IntegerExponents
public import OSR.Toolkit.ReductionFormula
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_02_01Rule015SinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule009TwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule060TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.1 #30: lowering `m` by 2. -/
theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.conditions
      rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.body
      rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.result rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn3, hn4, hn5, he1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1n.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : m + n = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_off_all_cuts : rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.HoldsOffAllCuts .complex :=
  rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction.conditions rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction.body rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction.result rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, Hg1, Ho2, -, -, -, -, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f * (2 * m + 1) ≠ 0 := by
    rw [show a * f * (2 * m + 1) = a * f * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H5)) (hn1)
  have hn3 : a * b * (2 * m + 1) ≠ 0 := by
    rw [show a * b * (2 * m + 1) = a * b * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H4)) (hn1)
  refine ⟨⟨hp3.1, hp4.1⟩, ⟨⟨⟨H8, H9⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * b * (a * d * n + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x))) / (a * (2 * m + 1) * (a + b * I.sin
      (e + f * x)) * (c + d * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * (a * d * n + b * c * m + b * d * m * I.sin (e + f * x) + b * d * n * I.sin
      (e + f * x)))) / (a * b * (2 * m + 1) * (a + b * I.sin (e + f * x)) * (c + d * I.sin
      (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : 2 * m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

/-- integration.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "c")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.app2 .add (.var "m") (.var "n")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.int 3) (.var "m")) (.app2 .mul (.int 2) (.var "n"))) (.app2 .mul (.int (-1)) (.int 2)))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int (-2)))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "m") (.int 1)]
  priority := 18608
  description := "RUBI 4.1.2.1 #30"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:30" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#30"

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.1.2.1 #30 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.conditions rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.body rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.result rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.integrals) :
    ReductionHolds I "x" (rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.conditions ++ [.ne (.var "m") (.int 0), .ne (.var "m") (.int 1)]) rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.body rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.result
      rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero_or_identity R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  have i0 : I.toInt? (0 : 𝕜) = some 0 := by simpa using I.toInt?_cast 0
  refine (fun q r => ⟨q.1, q.2.1, q.2.2, r⟩ : (_ ∧ _ ∧ _) → _ → _) ?_ ?_
  · integer_reading [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction] at hc h0
    clear hF h i0
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = derivativeExpr, env "e" = e,
      env "f" = f, env "m" = m, env "n" = n at *
    casesm* _ ∧ _
    casesm* Exists _, And _ _
    subst_vars
    try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
    integer_obligations []
  by_cases hab : env "a" = 0 ∧ env "b" = 0
  · -- the first base is 0 everywhere, and both sides are 0
    obtain ⟨ha, hb⟩ := hab
    integer_reading [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction] at hc h0
    obtain ⟨k, hk, hk0⟩ : ∃ k : ℤ, env "m" = k ∧ 0 < k := by
      clear hF h
      casesm* _ ∧ _
      casesm* Exists _, And _ _
      refine ⟨_, by assumption, ?_⟩
      simp_all
      omega
    have h1 : (0 : 𝕜) ^ k = 0 := zero_zpow k hk0.ne'
    exact .inr (by simp [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction, eval, derivativeExpr, ha, hb, hk, I.toInt?_cast, h1])
  left
  integer_reading [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction] at hc h0
  clear hF h i0
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = derivativeExpr, env "e" = e,
    env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  casesm* Exists _, And _ _
  subst_vars
  try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
  have z0 := T.eventually_add_mul_sin_ne_zero_of_or e hab (f := f) (by assumption) t
  have z1 := T.eventually_add_mul_sin_linear_ne_zero c e (b := derivativeExpr) (by assumption) (f := f) (by assumption) t
  integer_obligations [z0, z1]

theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate.Holds .real :=
  rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_real

theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate.Holds .complex :=
  rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_off_all_cuts

end

theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction) rfl [] (by simp [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction, rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate]) (by simp) rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_real.off_all_cuts_real

theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction) rfl [] (by simp [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction, rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate]) (by simp) rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_off_all_cuts

end

end OSR.Rubi
