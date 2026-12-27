module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules069To070OfXAndQuadraticBinomialSquaredByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Inverse tangent over the squared quadratic weight -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate with
  id := "integration.rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:62"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.var "p") (.int 2)) (.int 0)] }

def rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.body rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.result
      rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions, rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hb, hpOne, hpTwo⟩ := hcs
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hpTwo' : p + (1 + 1) ≠ 0 := by simpa only [one_add_one_eq_two] using hpTwo
  subst he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, (((¬b = 0 ∧ ¬c = 0) ∧ ¬d = 0) ∧ ¬p + 1 = 0) ∧ ¬d + (c ^ 2 * d) * x ^ 2 =
    0 ∨ P.powDefined (b * c * d * (p + 1) * (d + c ^ 2 * d * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + c ^ 2 * d * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, (((¬b ^ 2 = 0 ∧ ¬(c ^ 2 * d) = 0) ∧ ¬p + 1 = 0) ∧ ¬p + 2 = 0) ∧ ¬d +
    (c ^ 2 * d) * x ^ 2 = 0 ∨ P.powDefined (b ^ 2 * (c ^ 2 * d) * (p + 1) * (p + 2) *
    (d + c ^ 2 * d * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + c ^ 2 * d * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_neg).fun_add ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).add_const
    _).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind)))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 1) = P.pow (a + b * I.arctan ((c * t)⁻¹)) p
    * (a + b * I.arctan ((c * t)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 2) = P.pow (a + b * I.arctan ((c * t)⁻¹)) p
    * (a + b * I.arctan ((c * t)⁻¹)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 2) = W2 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W3 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp; ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz5
  grind

theorem rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide))) fun E _ =>
    rubi05_03_04Rule070XTimesPowerOfLinearInArccotOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction with
  id := "integration.rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:61"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "b") (.int 0), .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.var "p") (.int 2)) (.int 0)] }

def rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_of_laws (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions.conditions rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions.body rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions.result rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions, rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, H2, H3, hn1, hn4⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 2) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x)) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.arctan (c * x)) (e := p + 2 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have H4 : d ≠ 0 := by
    intro h
    exact H8 (by simp [h])
  have hn2 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H6) (by linear_combination h)
  have hn3 : b * c * d * (p + 1) * (d + c ^ 2 * d * x ^ 2) ≠ 0 := by
    rw [show b * c * d * (p + 1) * (d + c ^ 2 * d * x ^ 2) = (p + 1) * b * c * d ^ 2 * (c ^ 2
        * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H2)) (H3)) (pow_ne_zero _ H4))
        (hn2)
  have hn5 : b ^ 2 * (c ^ 2 * d) * (p + 1) * (p + 2) * (d + c ^ 2 * d * x ^ 2) ≠ 0 := by
    rw [show b ^ 2 * (c ^ 2 * d) * (p + 1) * (p + 2) * (d + c ^ 2 * d * x ^ 2) = (p + 1)
        * (p + 2) * b ^ 2 * c ^ 2 * d ^ 2 * (c ^ 2 * x ^ 2 + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn4))
        (pow_ne_zero _ H2)) (pow_ne_zero _ H3)) (pow_ne_zero _ H4)) (hn2)
  have hn6 : b ^ 2 * (p + 1) * (p + 2) ≠ 0 := by
    rw [show b ^ 2 * (p + 1) * (p + 2) = (p + 1) * (p + 2) * b ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (hn4)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨H6, hp2.1⟩, H8⟩, ⟨⟨⟨⟨⟨H6, hp1.1⟩, hn3⟩, ⟨H6, hp2.1⟩, hn5⟩, hn6⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H6 rfl, fun _ => FunctionHasDerivativeAt.arctan ac H6 rfl⟩, ?_⟩
  have hx1 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H6)
  have hn7 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn8 : d + c ^ 2 * d * x ^ 2 ≠ 0 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring]
    exact mul_ne_zero (H4) (hn2)
  have hn9 : p + 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : 1 + (c * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  generalize eD4 : p + 2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _))
    fun E _ => rubi05_03_04Rule069XTimesPowerOfLinearInArctanOverQuadraticBinomialSquaredReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
