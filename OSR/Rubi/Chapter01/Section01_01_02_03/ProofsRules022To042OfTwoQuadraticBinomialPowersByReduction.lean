module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules022To059
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConditionWeakening

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem p_add_one_conditions [CharZero 𝕜] (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    {strong weak : List Condition} (ho : .gt (.int (-1)) (.var "p") ∈ strong)
    (h : weak ⊆ .ne (.app2 .add (.var "p") (.int 1)) (.int 0) :: strong) :
    ConditionsImply I P strong weak := by
  intro env hs c hc
  rcases List.mem_cons.1 (h hc) with rfl | hmem
  · have hp : I.lt (env "p") (-1) := by simpa [evalWithPowers] using (hs _ ho).2.2
    have hn : env "p" + 1 ≠ 0 := fun he =>
      O.combination _ _ _ _ 1 0 0 (by decide) hp hp (by push_cast; linear_combination -he)
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hn
  · exact hs _ hmem

def rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:55"
  conditions := [.ne (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "p") (.var "q"))) (.int 1)) (.int 0)] }

def rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  have hn2 := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + -1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x ^ 2) p
      * (a + b * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp3.1, hp4.1⟩, ⟨⟨⟨H6, H7⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx2 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x ^ 2) q = X2 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  generalize eD3 : 2 * (p + q) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction.body rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction.result rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      intro env hs
      have hp := (hs (.gt (.var "p") (.int 0)) (by simp [rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction])).2.2
      have hq := (hs (.gt (.var "q") (.int 0)) (by simp [rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction])).2.2
      simp [evalWithPowers] at hp hq
      have hn : 2 * (env "p" + env "q") + 1 ≠ 0 := fun h =>
        O.combination _ _ _ _ 2 2 1 (by decide) hp hq (by push_cast; linear_combination h)
      simpa [rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hn)
    (rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction.heads rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction.heads rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule042TwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions : CalculusRule := { rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion with
  id := "integration.rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:37"
  conditions := [.ne (.var "d") (.int 0)] }

noncomputable def rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion.heads

theorem rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.conditions rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.body rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.result rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions, rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  have H5 := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x ^ 2) p
      * (a + b * x ^ 2)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  refine ⟨⟨hp1.1, hp1.1, H7⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : a + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion, rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions]))
    (rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads, rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion.heads, Heads.denominator], fun E _ => rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions.heads, rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion.heads, Heads.denominator],
      fun E _ => rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion.heads, Heads.denominator], fun E _ => rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion.heads, Heads.denominator],
      fun E _ => rubi01_01_02_03Rule022QuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:50"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H2, hn1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : 2 * a * (p + 1) ≠ 0 := by
    rw [show 2 * a * (p + 1) = 2 * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H8⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x ^ 2) q = X2 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction.body rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction.result rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply p_add_one_conditions O (by simp [rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction.heads rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction.heads rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule037TwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:51"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

def rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H2, H3, hn1⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1 + -1) (r := P.pow (c + d * x ^ 2) q
      * ((c + d * x ^ 2) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 2) (r := P.pow (c + d * x ^ 2) q
      * ((c + d * x ^ 2) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn2 : 2 * a * b * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (hn1)
  refine ⟨⟨hp1.1, hp5.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x ^ 2) q = X2 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction.body rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction.result rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply p_add_one_conditions O (by simp [rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction.heads rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction.heads rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule038TwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:52"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

def rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H2, hn2, H1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x ^ 2) (e := q + 1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + 1 + -1) (r := P.pow (c + d
      * x ^ 2) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : 2 * a * (p + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show 2 * a * (p + 1) * (b * c + -1 * a * d) = (-2) * (a * d - b * c) * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H2)) (hn2)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x ^ 2) q = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction.body rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction.result rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply p_add_one_conditions O (by simp [rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction.heads rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction.heads rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule039TwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:54"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.var "p") (.var "q"))) (.int 1)) (.int 0)] }

def rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨H4, H2⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1 + -1) (r := P.pow (c + d * x ^ 2) q
      * ((c + d * x ^ 2) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 2) (r := P.pow (c + d * x ^ 2) q
      * ((c + d * x ^ 2) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨H8, hp5.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (H4) (H2)⟩, mul_ne_zero (H4) (H2)⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c + d * x ^ 2) q = X2 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : 2 * (p + q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction.body rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction.result rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction, rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions]))
    (rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction.heads rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction.heads rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_03Rule041TwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "p" = p, env "c" = c, env "d" = d at *
  obtain ⟨hK, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have p1 := L.shift (e := p + 1) 1 1 h1 rfl (by push_cast; ring) rfl
  refine ⟨⟨h1, p1.1, h2⟩, ⟨hK, hK⟩, ?_⟩
  rw [p1.2, zpow_one, zpow_one]
  generalize P.pow (a + b * x ^ 2) p = X at *
  generalize eK : b * c + -1 * a * d = K at *
  generalize eA : c + d * x ^ 2 = A at *
  field_simp
  subst eK eA
  ring

theorem rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion.heads, Heads.denominator],
      fun E _ => rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion.heads, Heads.denominator],
      fun E _ => rubi01_01_02_03Rule023QuadraticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
