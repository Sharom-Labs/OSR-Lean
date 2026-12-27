module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.ProofsRules026To050OfXPowerAndQuadraticBinomialPowerByReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Weaker conditions for Rules026To050 -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

def rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate with
  id := "integration.rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:49"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions.conditions
      rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions.body
        rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions.result
      rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions, rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerate, rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction, rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn2, hg2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 2) = P.pow (e * t) m * (e * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (e * t) (m + 1) = W3 at *
  generalize P.pow (e * t) (m + 2) = W4 at *
  generalize P.pow (e * t) m = W5 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw2 hz2
  grind

theorem rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions_holds_real : rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real
  :=
  rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions_holds_complex : rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule031XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialSquaredReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

def rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion with
  id := "integration.rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m:49"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

theorem rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions.conditions rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions.body
      rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions.result rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions, rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hr := hcs
  obtain ⟨hX, hD⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_neg_two hx
  have he := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  have hA := hz.mono fun x h => (Or.inl h.1 : _ ∨ P.powDefined (a + b * x ^ 2) (-1))
  have hC := hz.mono fun x h => (Or.inl h.2 : _ ∨ P.powDefined (c + d * x ^ 2) (-1))
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hr, ?_⟩⟩
  convert (h1.const_mul (-(a * e ^ 2 * (b * c + -(a * d))⁻¹))).add
    (h2.const_mul (c * e ^ 2 * (b * c + -(a * d))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_two m hX0]
  generalize P.pow (e * t) m = X
  generalize hs : b * c + -(a * d) = s at hr ⊢
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hs, ← hzA, ← hzC]
  ring

theorem rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions_holds_real : rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions_holds_complex : rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule049XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers : CalculusRule := { rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:20"
  conditions := [.defined (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))),
    .defined (.pow (.var "b") (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

/-- The heads `rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.heads : List OSR.HeadSemantics := []

theorem rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.conditions rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.body rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.result rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers, rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    L.pow.pow_neg_one, I.toInt?_eq] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨-, ha⟩, ⟨-, hb⟩, hn1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2))
    1 1 H8 rfl (by push_cast; ring) (by simp)
  have hp4 := L.shift (v := b) (e := m * 2⁻¹ + 1) (r := P.pow b (m * 2⁻¹) * b)
    1 1 hb rfl (by push_cast; ring) (by simp)
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p)
    1 0 H8 rfl (by push_cast; ring) (by simp)
  have hp7 := L.shift (v := x) (e := m + -1 * 2) (r := P.pow x m * (x ^ 2)⁻¹)
    1 (-2) H7 rfl (by push_cast; ring) (by simp [zpow_neg])
  simp only [hp3.2, hp4.2, hp5.2, hp7.2]
  have hb0 := L.pow.ne_zero _ _ hb
  have hbP := L.pow_ne hb
  have hn2 : 2 * (P.pow b (m * 2⁻¹) * b) * (p + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hbP hb0)) hn1
  refine ⟨⟨hp3.1, ⟨⟨⟨hb, hp7.1⟩, ha⟩, (L.pow.ne_zero _ _ H8)⟩, ha⟩, ⟨⟨⟨ha, hp3.1⟩,
      hp4.1, hn2⟩, hp4.1, hn2⟩, ?_⟩
  have hx1 := L.pow_ne H7
  have hx2 := L.pow.ne_zero _ _ H7
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow x m = X2 at *
  generalize P.pow (-1 * a) (m * 2⁻¹ + -1 * 1) = X3 at *
  generalize P.pow b (m * 2⁻¹) = X4 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.heads rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.heads], fun E _ =>
    rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.heads rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.heads], fun E _ =>
    rubi01_01_02_04Rule026XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers : CalculusRule := { rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:21"
  conditions := [.defined (.pow (.app2 .mul (.int (-1)) (.var "a")) (.app2 .add (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))),
    .defined (.pow (.var "b") (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

/-- The heads `rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers` uses, with their registered meanings. -/
noncomputable def rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.heads : List OSR.HeadSemantics := []

theorem rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.conditions rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.body rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.result rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers, rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    L.pow.pow_neg_one, I.toInt?_eq] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨⟨-, ha⟩, ⟨-, hb⟩, hn1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b * x ^ 2))
    1 1 H8 rfl (by push_cast; ring) (by simp)
  have hp4 := L.shift (v := b) (e := m * 2⁻¹ + 1) (r := P.pow b (m * 2⁻¹) * b)
    1 1 hb rfl (by push_cast; ring) (by simp)
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x ^ 2) p)
    1 0 H8 rfl (by push_cast; ring) (by simp)
  have hp7 := L.shift (v := x) (e := -1 * m + 2) (r := (P.pow x m)⁻¹ * x ^ 2)
    (-1) 2 H7 rfl (by push_cast; ring) (by simp [zpow_neg])
  have hp8 := L.shift (v := x) (e := -1 * m) (r := (P.pow x m)⁻¹)
    (-1) 0 H7 rfl (by push_cast; ring) (by simp [zpow_neg])
  simp only [hp3.2, hp4.2, hp5.2, hp7.2, hp8.2]
  have hb0 := L.pow.ne_zero _ _ hb
  have hbP := L.pow_ne hb
  have hn2 : 2 * (P.pow b (m * 2⁻¹) * b) * (p + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hbP hb0)) hn1
  refine ⟨⟨⟨H7, hp3.1⟩, ⟨⟨hb, ha, hp7.1⟩, (L.pow.ne_zero _ _ H8)⟩, ha, hp8.1⟩,
      ⟨⟨⟨ha, hp3.1⟩, hp4.1, hn2⟩, hp4.1, hn2⟩, ?_⟩
  have hx1 := L.pow_ne H7
  have hx2 := L.pow.ne_zero _ _ H7
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx3 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow x m = X2 at *
  generalize P.pow (-1 * a) (m * 2⁻¹ + -1 * 1) = X3 at *
  generalize P.pow b (m * 2⁻¹) = X4 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.heads rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.heads], fun E _ =>
    rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.heads rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers.heads], fun E _ =>
    rubi01_01_02_04Rule027XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDefinedCoefficientPowers_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi
