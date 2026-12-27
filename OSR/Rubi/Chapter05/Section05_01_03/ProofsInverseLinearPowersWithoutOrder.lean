module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HalfShiftInverseWeight
import OSR.Toolkit.InverseLinearProductOrders
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.RealSumPowers

/-! # Combining the two linear powers without order tests. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The inverse function already places the product of the two factors on the root domain. -/
def rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder : CalculusRule := { rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting with
  id := "integration.rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder"
  conditions := [
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .eq (.pow (.var "e") (.int 2)) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))),
    .gt (.pow (.var "d") (.int 2)) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1))))] }

private theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) (R : RealSumPowers I P)
    (S : PositiveScaleLaws I P) (B : InverseLinearProductDomain I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder.conditions rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder.body rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder.result rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder, rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "f" = f, env "g" = g, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, hd, ⟨he, hg⟩⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hw := L.lt_neg _ hg
  have hdd : I.lt 0 (d * d) := by rwa [← pow_two]
  have h4 : f + g * x = -(g * e⁻¹) * (d + -(e * x)) := by
    field_simp
    linear_combination hq1
  have h5 : d * d * (1 + -1 * c ^ 2 * x ^ 2) = (d + e * x) * (d + -(e * x)) := by
    linear_combination x ^ 2 * hq2
  rw [h4] at h2 ⊢
  obtain ⟨h6, h7, h8⟩ := L.scale _ _ q (.inr hw) h2
  have hU := L.pow.ne_zero _ _ h1
  have hV := L.pow.ne_zero _ _ h7
  have hZ : I.rootDefined (1 + -1 * c ^ 2 * x ^ 2) 2 :=
    Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ h3.1)
  have hNZ : 1 + -1 * c ^ 2 * x ^ 2 ≠ 0 := fun h => (mul_ne_zero hU hV) (by rw [← h5, h, mul_zero])
  have hRoot := rootDefined_of_positive_scale L.toInterpretationLaws S hdd hZ hNZ h5.symm
  have h9 := B d (e * x) q hd hU (by simpa only [sub_eq_add_neg] using hRoot)
    (by simpa only [sub_eq_add_neg] using h7)
  have h9' : P.powDefined (d + -(e * x)) q := by simpa only [sub_eq_add_neg] using h7
  obtain ⟨h11, h12⟩ := R.mul d (e * x) q hd h9 (by simpa only [sub_eq_add_neg] using h9')
  simp only [sub_eq_add_neg] at h11 h12
  rw [← h5] at h11 h12
  obtain ⟨h13, h14, h15⟩ := L.scale _ _ q (.inr hdd) h11
  have hw0 := (L.root_of_pos _ hw).2
  have h16 := L.scale_mul _ _ q (.inr hw) hw0 h13
  have h17 := (L.scale _ _ q (.inr hw) h16).2.2
  have p1 := L.pow_eq_of_two_exponent_integer_shift (e := p + -1 * q) 1 (-1) 0 h1 h9 rfl (by push_cast; ring) rfl
  have h18 := L.pow_ne h9
  rw [h15] at h12
  rw [show -1 * d ^ 2 * g * e⁻¹ = -(g * e⁻¹) * (d * d) by ring, h17, h8, p1.2]
  refine ⟨⟨⟨p1.1, h14⟩, h3⟩, ⟨he, h16⟩, ?_⟩
  rw [zpow_one, zpow_neg_one, zpow_zero, mul_one]
  generalize P.pow (a + b * I.fn .arcsin (c * x)) n = X1 at *
  generalize P.pow (d + e * x) q = X2 at *
  generalize P.pow (d + e * x) p = X3 at *
  generalize P.pow (d + -(e * x)) q = X4 at *
  generalize P.pow (-(g * e⁻¹)) q = X5 at *
  generalize P.pow (d * d) q = X6 at *
  generalize P.pow (1 + -1 * c ^ 2 * x ^ 2) q = X7 at *
  field_simp
  linear_combination X5 * X3 * X1 * h12
/-- No additional heads are used. -/
def rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder.heads : List HeadSemantics := []

theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder.heads rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder.heads], fun E _ => rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder_holds_of_laws
    (InterpretationLawsNearPoint.realWithHeads E) (RealSumPowers.realWithHeads E)
    (PositiveScaleLaws.realWithHeads E) (InverseLinearProductDomain.real E)
    (inverseFunctionDerivativeLaws_realWithHeads E)⟩

theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder.heads rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder.heads], fun E _ => rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder_holds_of_laws
    (InterpretationLawsNearPoint.complexWithHeads E) (RealSumPowers.complexWithHeads E)
    (PositiveScaleLaws.complexWithHeads E) (InverseLinearProductDomain.complex E)
    (inverseFunctionDerivativeLaws_complexWithHeads E)⟩

/-- The source has a real value with `p - q = -1`. -/
theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder_instance :
    let env : String → ℝ := fun k => if k = "x" then 1 / 2 else if k = "p" then 0 else if k = "g" then -1 else 1
    AllConditionsHold .real .real env rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder.body := by
  norm_num [rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithoutOrder, rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]
  left
  have h := Real.arcsin_nonneg.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
  linarith

/-- The inverse function already places the product of the two factors on the root domain. -/
def rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder : CalculusRule := { rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting with
  id := "integration.rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder"
  conditions := [
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .eq (.pow (.var "e") (.int 2)) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))),
    .gt (.pow (.var "d") (.int 2)) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1))))] }

private theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) (R : RealSumPowers I P)
    (S : PositiveScaleLaws I P) (B : InverseLinearProductDomain I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder.conditions rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder.body rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder.result rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder, rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "f" = f, env "g" = g, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, hd, ⟨he, hg⟩⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hw := L.lt_neg _ hg
  have hdd : I.lt 0 (d * d) := by rwa [← pow_two]
  have h4 : f + g * x = -(g * e⁻¹) * (d + -(e * x)) := by
    field_simp
    linear_combination hq1
  have h5 : d * d * (1 + -1 * c ^ 2 * x ^ 2) = (d + e * x) * (d + -(e * x)) := by
    linear_combination x ^ 2 * hq2
  rw [h4] at h2 ⊢
  obtain ⟨h6, h7, h8⟩ := L.scale _ _ q (.inr hw) h2
  have hU := L.pow.ne_zero _ _ h1
  have hV := L.pow.ne_zero _ _ h7
  have hZ : I.rootDefined (1 + -1 * c ^ 2 * x ^ 2) 2 :=
    Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsin_root _ ((ic.arccos_iff _).1 h3.1))
  have hNZ : 1 + -1 * c ^ 2 * x ^ 2 ≠ 0 := fun h => (mul_ne_zero hU hV) (by rw [← h5, h, mul_zero])
  have hRoot := rootDefined_of_positive_scale L.toInterpretationLaws S hdd hZ hNZ h5.symm
  have h9 := B d (e * x) q hd hU (by simpa only [sub_eq_add_neg] using hRoot)
    (by simpa only [sub_eq_add_neg] using h7)
  have h9' : P.powDefined (d + -(e * x)) q := by simpa only [sub_eq_add_neg] using h7
  obtain ⟨h11, h12⟩ := R.mul d (e * x) q hd h9 (by simpa only [sub_eq_add_neg] using h9')
  simp only [sub_eq_add_neg] at h11 h12
  rw [← h5] at h11 h12
  obtain ⟨h13, h14, h15⟩ := L.scale _ _ q (.inr hdd) h11
  have hw0 := (L.root_of_pos _ hw).2
  have h16 := L.scale_mul _ _ q (.inr hw) hw0 h13
  have h17 := (L.scale _ _ q (.inr hw) h16).2.2
  have p1 := L.pow_eq_of_two_exponent_integer_shift (e := p + -1 * q) 1 (-1) 0 h1 h9 rfl (by push_cast; ring) rfl
  have h18 := L.pow_ne h9
  rw [h15] at h12
  rw [show -1 * d ^ 2 * g * e⁻¹ = -(g * e⁻¹) * (d * d) by ring, h17, h8, p1.2]
  refine ⟨⟨⟨p1.1, h14⟩, h3⟩, ⟨he, h16⟩, ?_⟩
  rw [zpow_one, zpow_neg_one, zpow_zero, mul_one]
  generalize P.pow (a + b * I.fn .arccos (c * x)) n = X1 at *
  generalize P.pow (d + e * x) q = X2 at *
  generalize P.pow (d + e * x) p = X3 at *
  generalize P.pow (d + -(e * x)) q = X4 at *
  generalize P.pow (-(g * e⁻¹)) q = X5 at *
  generalize P.pow (d * d) q = X6 at *
  generalize P.pow (1 + -1 * c ^ 2 * x ^ 2) q = X7 at *
  field_simp
  linear_combination X5 * X3 * X1 * h12
/-- No additional heads are used. -/
def rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder.heads : List HeadSemantics := []

theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder.heads rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder.heads], fun E _ => rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder_holds_of_laws
    (InterpretationLawsNearPoint.realWithHeads E) (RealSumPowers.realWithHeads E)
    (PositiveScaleLaws.realWithHeads E) (InverseLinearProductDomain.real E)
    (inverseFunctionDerivativeLaws_realWithHeads E)⟩

theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder.heads rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder.heads], fun E _ => rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder_holds_of_laws
    (InterpretationLawsNearPoint.complexWithHeads E) (RealSumPowers.complexWithHeads E)
    (PositiveScaleLaws.complexWithHeads E) (InverseLinearProductDomain.complex E)
    (inverseFunctionDerivativeLaws_complexWithHeads E)⟩

/-- The source has a real value with `p - q = -1`. -/
theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder_instance :
    let env : String → ℝ := fun k => if k = "x" then 1 / 2 else if k = "p" then 0 else if k = "g" then -1 else 1
    AllConditionsHold .real .real env rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder.conditions ∧
      TermIsDefined .real .real env rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder.body := by
  norm_num [rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewritingWithoutOrder, rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]
  left
  linarith [Real.arccos_nonneg (1 / 2)]

end OSR.Rubi
