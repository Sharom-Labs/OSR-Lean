module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluated.heads rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluated.heads rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule021XPowerTimesBinomialPowerOverBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.x rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.body rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.result
      rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 6) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))) (hc _
    (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))) (hc _
    (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))

theorem rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_04Rule026XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction.conditions rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction.body rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction.result rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, Ho1, -, -, -, -, -, -, -, -, -, -, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b
      * P.pow x n) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2, hp5.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b * e * n * (p + 1) ≠ 0 := by
    rw [show a * b * e * n * (p + 1) = a * b * e * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H2)) (H6)) (hn1)
  have hn3 : a * b * n * (p + 1) ≠ 0 := by
    rw [show a * b * n * (p + 1) = a * b * n * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) (H6)) (hn1)
  refine ⟨⟨H9, H10, hp4.1⟩, ⟨⟨⟨hp1.1, H10, hp4.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction.heads rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction.heads], fun E _ =>
    rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction.heads rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction.heads], fun E _ =>
    rubi01_01_03_04Rule017XPowerTimesBinomialPowerTimesBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction.conditions rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction.body rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction.result rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "a1" = a1, env "b1" = b1, env "non2" = non2,
      env "p" = p, env "a2" = a2, env "b2" = b2, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨rfl, hq1, Ho1, -, -, -, -, -, -, -, -, -, -, -, -, H1, H2, H3, H4, H5, H6, H7, H8, H9,
      H10⟩ := hc
  obtain rfl : a1 = -(a2 * b1) / b2 := (eq_div_iff (H7)).2 (by linear_combination hq1)
  obtain ⟨⟨⟨H11, H12, H13⟩, H14, H15⟩, H16⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := P.pow x (n * 2⁻¹) ^ 2) 2 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n * 2⁻¹ + -1) (r := P.pow x (n * 2⁻¹) * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n * 2⁻¹)) p * (-(a2
      * b1) / b2 + b1 * P.pow x (n * 2⁻¹))) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p * (a2 + b2 * P.pow x (n * 2⁻¹))) 1 1 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := -(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (-(a2 * b1) / b2 + b1 * P.pow x (n
      * 2⁻¹)) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.shift (v := a2 + b2 * P.pow x (n * 2⁻¹)) (e := p + 1 + -1) (r := P.pow (a2 + b2
      * P.pow x (n * 2⁻¹)) p) 1 0 H15 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : -(a2 * b1) / b2 * a2 * b1 * b2 * e * n * (p + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * b1 * b2 * e * n * (p + 1) = (-1) * e * n * (p + 1) * a2 ^ 2
        * b1 ^ 2 by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H1))
        (H10)) (hn1)) (pow_ne_zero _ H6)) (pow_ne_zero _ H4)
  have hn3 : -(a2 * b1) / b2 * a2 * b1 * b2 * n * (p + 1) ≠ 0 := by
    rw [show -(a2 * b1) / b2 * a2 * b1 * b2 * n * (p + 1) = (-1) * n * (p + 1) * a2 ^ 2
        * b1 ^ 2 by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H10)) (hn1))
        (pow_ne_zero _ H6)) (pow_ne_zero _ H4)
  refine ⟨⟨⟨H11, H12, hp5.1⟩, H12, hp6.1⟩, ⟨⟨⟨⟨hp2.1, H12, hp5.1⟩, H12, hp6.1⟩, hn2⟩, hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x (n * 2⁻¹) = X1 at *
  generalize P.pow (e * x) m = X2 at *
  generalize P.pow (-(a2 * b1) / b2 + b1 * X1) p = X3 at *
  generalize P.pow (a2 + b2 * X1) p = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction.heads rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction.heads], fun E _ =>
    rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction.heads rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction.heads], fun E _ =>
    rubi01_01_03_04Rule018XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

end OSR.Rubi

/-! ### Corrected rules that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed monomial extraction, where the powers of the new base `x` have values. -/
def rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts : CalculusRule := { rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewriting with
  id := "integration.rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts"
  offCutComplex := [.var "x"]
  description := "Monomial power extraction away from the cut of x" }

def rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `m = 1`, `n = 3`, `p = q = 1/2`, `k(p) = 0`, other coefficients `1`, at `x = 1`. -/
theorem rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts.heads rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have O := InterpretationLawsNearPoint.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts, rubi01_01_03_04Rule002TwoXPowersTimesBinomialPowerRewriting, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at hc hF ⊢
  generalize I.ext.fn "k" [p] = j at hc hF ⊢
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = (k : ℂ) := by assumption
  refine ⟨⟨.of_forall (fun _ => trivial), HasNonzeroDerivativeNear.var t⟩, fun cut => ?_⟩
  let U : ℂ → ℂ := fun x => b * P.pow x n
  have hv (r : ℂ) : P.powDefined t r := .inl cut
  have ho (r : ℂ) : P.powDefined 1 r := .inl (by simp [Complex.mem_slitPlane_iff])
  have ht : t ≠ 0 := Complex.slitPlane_ne_zero cut
  have ha : P.powDefined (e * t) m := by assumption
  have hscale : (∃ k : ℤ, m = k) ∨ I.lt 0 e := by assumption
  obtain ⟨haD, -, haE⟩ := O.scale e t m hscale ha
  have hU : P.powDefined (U t) p := by assumption
  have l : HasLogarithmicDerivativeAt (fun x : ℂ => x) t⁻¹ t :=
    ⟨ht, (hasDerivAt_id' t).congr_deriv (by simp [ht])⟩
  have h10 : P.pow 1 0 = 1 := pow_one_zero L
  have idU : ∀ᶠ x in 𝓝 t, U x = b * P.pow x n * P.pow 1 0 * P.pow 1 0 :=
    .of_forall fun _ => by simp only [U, h10, mul_one]
  have hOne := HasLogarithmicDerivativeAt.const (c := (1 : ℂ)) one_ne_zero t
  obtain ⟨b0, hD, hN, dh, he⟩ := L.hasDerivAt_product_pow_factor_zero (k := k) (e := p + -1 * (k : ℂ)) rfl idU hU l hOne hOne hv ho ho
  simp only [zero_mul, pow_one_zero L, mul_one] at hN dh he
  have eSum := (L.alg.add t m (n * p) (hv _) (hv _)).2
  have dk := L.pow.int_defined b k b0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or]
    repeat' first | assumption | exact hv _ | apply And.intro
  · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or]
    repeat' first | assumption | exact hv _ | exact hD | exact hN | exact dk | apply And.intro
  · simpa only [L.pow.pow_int, mul_assoc, mul_zero, U, P] using dh.const_mul (P.pow e m)
  · rw [haE, eSum]
    simp only [L.pow.pow_int]
    dsimp only [U, P] at he
    linear_combination (P.pow e m * P.pow t m * P.pow (c + d * P.pow t n) q) * he

end

end OSR.Rubi
