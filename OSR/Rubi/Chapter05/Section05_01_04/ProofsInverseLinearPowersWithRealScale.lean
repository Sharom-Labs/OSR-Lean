module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules039To060OfXPowerOverSqrtQuadraticBinomialAndGeneralForms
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

/-- The real printed scale can be negative when its power is integral. -/
def rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined : CalculusRule := { rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting with
  id := "integration.rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:51"
  conditions := [
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .eq (.pow (.var "e") (.int 2)) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))),
    .ne (.var "e") (.int 0),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))))] }

private theorem rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) (R : RealSumPowers I P)
    (S : PositiveScaleLaws I P) (B : InverseLinearProductDomain I P) (ic : InverseFunctionDerivativeLaws I)
    (hsq : ∀ v : 𝕜, v ≠ 0 → I.lt 0 (v ^ 2)) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined.conditions rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined.body rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined.result rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined, rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "h" = h₀, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "f" = f,
      env "g" = g, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, he, hw⟩ := hc
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hF
  replace hw : (∃ k : ℤ, q = k) ∨ I.lt 0 (-(g * e⁻¹)) := hw.imp_right (fun h => L.lt_neg _ h.2)
  have hd := hsq d (fun h => he (by simpa [h] using hq2))
  have hdd : I.lt 0 (d * d) := by rwa [← pow_two]
  have h4 : f + g * x = -(g * e⁻¹) * (d + -(e * x)) := by
    field_simp
    linear_combination hq1
  have h5 : d * d * (1 + -1 * c ^ 2 * x ^ 2) = (d + e * x) * (d + -(e * x)) := by
    linear_combination x ^ 2 * hq2
  rw [h4] at ⊢
  have h2' := h4 ▸ h2
  obtain ⟨h6, h7, h8⟩ := L.scale _ _ q hw h2'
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
  have hg0 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ h2) (by
    have hf0 : f = 0 := (mul_eq_zero.mp (by simpa [h] using hq1)).resolve_left he
    simp [h, hf0])
  have hw0 := neg_ne_zero.mpr (mul_ne_zero hg0 (inv_ne_zero he))
  have h16 := L.scale_mul _ _ q hw hw0 h13
  have h17 := (L.scale _ _ q hw h16).2.2
  have p1 := L.pow_eq_of_two_exponent_integer_shift (e := p + -1 * q) 1 (-1) 0 h1 h9 rfl (by push_cast; ring) rfl
  have h18 := L.pow_ne h9
  rw [h15] at h12
  rw [show -1 * d ^ 2 * g * e⁻¹ = -(g * e⁻¹) * (d * d) by ring, h17, h8, p1.2]
  refine ⟨⟨⟨⟨h0, p1.1⟩, h14⟩, h3⟩, ⟨he, h16⟩, ?_⟩
  rw [zpow_one, zpow_neg_one, zpow_zero, mul_one]
  generalize P.pow (a + b * I.fn .arcsin (c * x)) n = X1 at *
  generalize P.pow (d + e * x) q = X2 at *
  generalize P.pow (d + e * x) p = X3 at *
  generalize P.pow (d + -(e * x)) q = X4 at *
  generalize P.pow (-(g * e⁻¹)) q = X5 at *
  generalize P.pow (d * d) q = X6 at *
  generalize P.pow (1 + -1 * c ^ 2 * x ^ 2) q = X7 at *
  field_simp
  linear_combination P.pow (h₀ * x) m * X5 * X3 * X1 * h12
/-- No additional heads are used. -/
def rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined.heads : List HeadSemantics := []

theorem rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined.heads rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined.heads], fun E _ => rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewritingWithRealScaleDefined_holds_of_laws
    (InterpretationLawsNearPoint.realWithHeads E) (RealSumPowers.realWithHeads E)
    (PositiveScaleLaws.realWithHeads E) (InverseLinearProductDomain.real E)
    (inverseFunctionDerivativeLaws_realWithHeads E) (fun v hv => sq_pos_of_ne_zero hv)⟩

/-- The real printed scale can be negative when its power is integral. -/
def rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined : CalculusRule := { rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting with
  id := "integration.rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:52"
  conditions := [
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .eq (.pow (.var "e") (.int 2)) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))),
    .ne (.var "e") (.int 0),
    .or (.int (.var "q")) (.gt (.int 0) (.app2 .mul (.var "g") (.pow (.var "e") (.int (-1)))))] }

private theorem rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) (R : RealSumPowers I P)
    (S : PositiveScaleLaws I P) (B : InverseLinearProductDomain I P) (ic : InverseFunctionDerivativeLaws I)
    (hsq : ∀ v : 𝕜, v ≠ 0 → I.lt 0 (v ^ 2)) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined.conditions rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined.body rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined.result rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined, rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "h" = h₀, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "f" = f,
      env "g" = g, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, he, hw⟩ := hc
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hF
  replace hw : (∃ k : ℤ, q = k) ∨ I.lt 0 (-(g * e⁻¹)) := hw.imp_right (fun h => L.lt_neg _ h.2)
  have hd := hsq d (fun h => he (by simpa [h] using hq2))
  have hdd : I.lt 0 (d * d) := by rwa [← pow_two]
  have h4 : f + g * x = -(g * e⁻¹) * (d + -(e * x)) := by
    field_simp
    linear_combination hq1
  have h5 : d * d * (1 + -1 * c ^ 2 * x ^ 2) = (d + e * x) * (d + -(e * x)) := by
    linear_combination x ^ 2 * hq2
  rw [h4] at ⊢
  have h2' := h4 ▸ h2
  obtain ⟨h6, h7, h8⟩ := L.scale _ _ q hw h2'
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
  have hg0 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ h2) (by
    have hf0 : f = 0 := (mul_eq_zero.mp (by simpa [h] using hq1)).resolve_left he
    simp [h, hf0])
  have hw0 := neg_ne_zero.mpr (mul_ne_zero hg0 (inv_ne_zero he))
  have h16 := L.scale_mul _ _ q hw hw0 h13
  have h17 := (L.scale _ _ q hw h16).2.2
  have p1 := L.pow_eq_of_two_exponent_integer_shift (e := p + -1 * q) 1 (-1) 0 h1 h9 rfl (by push_cast; ring) rfl
  have h18 := L.pow_ne h9
  rw [h15] at h12
  rw [show -1 * d ^ 2 * g * e⁻¹ = -(g * e⁻¹) * (d * d) by ring, h17, h8, p1.2]
  refine ⟨⟨⟨⟨h0, p1.1⟩, h14⟩, h3⟩, ⟨he, h16⟩, ?_⟩
  rw [zpow_one, zpow_neg_one, zpow_zero, mul_one]
  generalize P.pow (a + b * I.fn .arccos (c * x)) n = X1 at *
  generalize P.pow (d + e * x) q = X2 at *
  generalize P.pow (d + e * x) p = X3 at *
  generalize P.pow (d + -(e * x)) q = X4 at *
  generalize P.pow (-(g * e⁻¹)) q = X5 at *
  generalize P.pow (d * d) q = X6 at *
  generalize P.pow (1 + -1 * c ^ 2 * x ^ 2) q = X7 at *
  field_simp
  linear_combination P.pow (h₀ * x) m * X5 * X3 * X1 * h12
/-- No additional heads are used. -/
def rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined.heads : List HeadSemantics := []

theorem rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined.heads rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined.heads], fun E _ => rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewritingWithRealScaleDefined_holds_of_laws
    (InterpretationLawsNearPoint.realWithHeads E) (RealSumPowers.realWithHeads E)
    (PositiveScaleLaws.realWithHeads E) (InverseLinearProductDomain.real E)
    (inverseFunctionDerivativeLaws_realWithHeads E) (fun v hv => sq_pos_of_ne_zero hv)⟩

end OSR.Rubi
