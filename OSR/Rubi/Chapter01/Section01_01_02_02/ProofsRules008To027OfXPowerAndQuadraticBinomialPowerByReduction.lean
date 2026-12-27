module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules008To040
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RootSubstitution
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

def rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution : CalculusRule := { rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution with
  id := "integration.rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:28"
  conditions := [.rat (.var "m"),
    .ne (.var "c") (.int 0)] }

def rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution.heads : List HeadSemantics := rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.heads

theorem rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution.x rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution.conditions rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution.body rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution.result
      rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution.integrals rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"c", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))))) (.var rfl) (by decide))

theorem rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.x rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.conditions rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.body rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.result
      rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.substs :=
  SubstitutionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution, rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution]))
    (rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution_holds_of_laws K A L D)

theorem rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution.heads rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution.heads, rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution.heads, rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution.heads rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution.heads, rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitutionRationalSubstitution.heads, rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.heads rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.heads rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_02Rule027XPowerTimesQuadraticBinomialPowerSubstitution.heads]) _ rfl)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:9"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

def rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction.heads

theorem rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  have hn1 := hc
  obtain ⟨H4, H5⟩ := hF
  have H1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by simp [h])
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c * x) (e := m + 2) (r := P.pow (c * x) m * (c * x) ^ 2) 1 2 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x ^ 2) p
      * (a + b * x ^ 2)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : c * (m + 1) ≠ 0 := by
    rw [show c * (m + 1) = c * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  have hn3 : c ^ 2 * (m + 1) ≠ 0 := by
    rw [show c ^ 2 * (m + 1) = (m + 1) * c ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H1)
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨hp1.1, H5⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      intro env hs
      have ho : I.lt (env "m") (-1) := by
        simpa [ConditionHoldsWithPowers, evalWithPowers] using (hs (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction])).2.2
      have hn : env "m" + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) ho ho
        (by push_cast; linear_combination -h)
      simp [rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hn])
    (rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads, rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads, rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule008XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:10"
  conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

def rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction.heads

theorem rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  have H1 := hc
  obtain ⟨H6, H7⟩ := hF
  have H2 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by simp [h])
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x ^ 2) p
      * (a + b * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H6, hp4.1⟩, ⟨⟨⟨hp1.1, H7⟩, mul_ne_zero (H2) (H1)⟩, H1⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : m + 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions]))
    (rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads, rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads, rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule009XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:14"
  conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)] }

def rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction.heads

theorem rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hn1, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hc0 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by simp [h])
  have hp1 := L.shift (v := c * x) (e := m + -1 * 1) (r := P.pow (c * x) m * (c
      * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := m + -1 * 1 + -1) (r := P.pow (c * x) m * ((c
      * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c * x) (e := m + -1 * 2) (r := P.pow (c * x) m * ((c
      * x) ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : 2 * b * (p + 1) ≠ 0 := by
    rw [show 2 * b * (p + 1) = 2 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨hp5.1, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H4) (by linear_combination c * h)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      intro env hs
      have ho : I.lt (env "p") (-1) := by
        simpa [ConditionHoldsWithPowers, evalWithPowers] using (hs (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction])).2.2
      have hn : env "p" + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) ho ho
        (by push_cast; linear_combination -h)
      simp [rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hn]
      simpa [evalWithPowers] using (hs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction])).2.2)
    (rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads, rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads, rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule013XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:15"
  conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "a") (.int 0)] }

def rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction.heads

theorem rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hn1, H3⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have H1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by simp [h])
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : 2 * a * c * (p + 1) ≠ 0 := by
    rw [show 2 * a * c * (p + 1) = 2 * a * c * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H1)) (hn1)
  have hn3 : 2 * a * (p + 1) ≠ 0 := by
    rw [show 2 * a * (p + 1) = 2 * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨H5, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      intro env hs
      have ho : I.lt (env "p") (-1) := by
        simpa [ConditionHoldsWithPowers, evalWithPowers] using (hs (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction])).2.2
      have hn : env "p" + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) ho ho
        (by push_cast; linear_combination -h)
      simp [rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hn]
      simpa [evalWithPowers] using (hs (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction])).2.2)
    (rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads, rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads, rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule014XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:24"
  conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "b") (.int 0)] }

def rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction.heads

theorem rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H1, H5⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hc0 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by simp [h])
  have hp1 := L.shift (v := c * x) (e := m + -1 * 1) (r := P.pow (c * x) m * (c
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := m + -1 * 1 + -1) (r := P.pow (c * x) m * ((c
      * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c * x) (e := m + -1 * 2) (r := P.pow (c * x) m * ((c
      * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H5) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination c * h)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : m + 2 * p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions]))
    (rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads, rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads, rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule023XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

def rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:26"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "a") (.int 0)] }

def rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction.heads

theorem rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hn1, H2⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have H1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by simp [h])
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c * x) m * (c * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c * x) (e := m + 2) (r := P.pow (c * x) m * (c * x) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : a * c * (m + 1) ≠ 0 := by
    rw [show a * c * (m + 1) = a * c * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : a * c ^ 2 * (m + 1) ≠ 0 := by
    rw [show a * c ^ 2 * (m + 1) = a * (m + 1) * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn1)) (pow_ne_zero _ H1)
  refine ⟨⟨hp5.1, H6⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      intro env hs
      have ho : I.lt (env "m") (-1) := by
        simpa [ConditionHoldsWithPowers, evalWithPowers] using (hs (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction])).2.2
      have hn : env "m" + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) ho ho
        (by push_cast; linear_combination -h)
      simp [rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hn]
      simpa [evalWithPowers] using (hs (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction])).2.2)
    (rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads, rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.heads, rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction.heads rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction.heads], fun E _ =>
    rubi01_01_02_02Rule025XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

end OSR.Rubi
