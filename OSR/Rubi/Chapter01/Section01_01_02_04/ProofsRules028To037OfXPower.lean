module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules028To067
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RootSubstitution
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_02_04.PowerRecurrenceConditionTransport
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_02_04Rule030XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule030XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialUnevaluated.heads rubi01_01_02_04Rule030XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule030XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_02_04Rule030XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule030XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialUnevaluated.heads rubi01_01_02_04Rule030XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule030XPowerTimesQuadraticBinomialPowerOverQuadraticBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.x rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.conditions rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.body rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.result
      rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl)
    (.mul_pow_int_literal_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))))) (.var rfl) (by
    decide))) (.pow (.app2 _ (.var rfl) (.mul_pow_int_literal_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem?
    (i := 4) rfl))))) (.var rfl) (by decide))

theorem rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_04Rule034XPowerTimesTwoQuadraticBinomialPowersSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:46"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.heads

theorem rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions.conditions rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions.body rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions.result rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d at *
  obtain ⟨H4, H5, hn1⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have H2 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by simp [h])
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : 2 * a * b * e * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * e * (p + 1) = 2 * a * b * e * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (H2)) (hn1)
  have hn3 : 2 * a * b * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (hn1)
  refine ⟨⟨H8, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.conditions rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.body rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.result rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "p" (by simp [rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction])
      simp [List.Subset, rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction])
    (rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions.heads rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions.heads, rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.heads], fun E _ =>
    rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions.heads rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions.heads, rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.heads], fun E _ =>
    rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.heads rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.heads], fun E _ =>
    rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.heads rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction.heads], fun E _ =>
    rubi01_01_02_04Rule028XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:53"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H4, hn1⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have he : e ≠ 0 := fun hz => (L.pow.ne_zero _ _ H7) (by simp [hz])
  have hp1 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + -1 * 1 + -1) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e * x) (e := m + -1 * 2) (r := P.pow (e * x) m * ((e
      * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : 2 * b * (p + 1) ≠ 0 := by
    rw [show 2 * b * (p + 1) = 2 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨⟨⟨hp6.1, hp2.1⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H9⟩, hn2⟩, hn2⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "p" (by simp [rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule035XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:54"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H4, H5, hn1⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have H2 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by simp [h])
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1 + -1) (r := P.pow (c + d * x ^ 2) q
      * ((c + d * x ^ 2) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 2) (r := P.pow (c + d * x ^ 2) q
      * ((c + d * x ^ 2) ^ 2)⁻¹) 1 (-2) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn2 : 2 * a * b * e * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * e * (p + 1) = 2 * a * b * e * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (H2)) (hn1)
  have hn3 : 2 * a * b * (p + 1) ≠ 0 := by
    rw [show 2 * a * b * (p + 1) = 2 * a * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (hn1)
  refine ⟨⟨⟨H8, hp2.1⟩, hp7.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "p" (by simp [rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule036XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

def rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:55"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

noncomputable def rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads : List HeadSemantics := rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction.heads

theorem rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.conditions rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.body rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.result rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q at *
  obtain ⟨H4, hn1⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have H2 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by simp [h])
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x ^ 2) (e := q + -1) (r := P.pow (c + d * x ^ 2) q * (c + d
      * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := c + d * x ^ 2) (e := q + -1 * 1) (r := P.pow (c + d * x ^ 2) q
      * (c + d * x ^ 2)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : 2 * a * e * (p + 1) ≠ 0 := by
    rw [show 2 * a * e * (p + 1) = 2 * a * e * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H2)) (hn1)
  have hn3 : 2 * a * (p + 1) ≠ 0 := by
    rw [show 2 * a * (p + 1) = 2 * a * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨⟨⟨H9, hp2.1⟩, hp6.1⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, H11⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize P.pow (c + d * x ^ 2) q = X3 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction.conditions rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction.body rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction.result rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      apply quadratic_power_add_one_conditions O "p" (by simp [rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction])
      simp [List.Subset, rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions, rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction])
    (rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions.heads, rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReductionDenominatorConditions_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction.heads rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction.heads], fun E _ =>
    rubi01_01_02_04Rule037XPowerTimesTwoQuadraticBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

end OSR.Rubi
