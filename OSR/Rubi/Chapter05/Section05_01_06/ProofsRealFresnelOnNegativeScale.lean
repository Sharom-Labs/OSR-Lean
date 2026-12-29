module

public import OSR.Rubi.Chapter05.Section05_01_06.ProofsFresnelWithWrittenTests
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.HalfAngleIntegralFunctions
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.VariableExcludedPoints

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-! On the negative real scale, negate the quadratic phase of the Fresnel integrals.
The cosine is unchanged and the sine changes sign. The half-angle factor is
locally constant after division by `x`, on either side of the isolated origin. -/

def Section05_01_06.negativeScaleFresnel (r : CalculusRule) (id : String) (order : Nat) : CalculusRule :=
  let x := Expr.var "x"
  let a := Expr.var "a"
  let b := Expr.var "b"
  let c := Expr.var "c"
  let d := Expr.var "d"
  let mul := Expr.app2 .mul
  let add := Expr.app2 .add
  let neg := Expr.app1 .neg
  let inv := fun y => Expr.pow y (.int (-1))
  let sqrt := fun y => Expr.app2 .root y (.int 2)
  let θ := Expr.app1 .arcsin (add c (mul d (.pow x (.int 2))))
  let A := mul a (mul (inv b) (inv (.int 2)))
  let X := mul θ (inv (.int 2))
  let R := sqrt (add a (mul b θ))
  let m := sqrt (mul (neg c) (mul (inv b) (inv (.const .pi))))
  let p := add (.app1 .cos X) (neg (mul c (.app1 .sin X)))
  let q := add (.app1 .cos X) (mul c (.app1 .sin X))
  let lp := add (.app1 .cos A) (mul c (.app1 .sin A))
  let lm := add (.app1 .cos A) (neg (mul c (.app1 .sin A)))
  let Fc := Expr.head ⟨"rubi1", "FresnelC"⟩ (.args [mul m R])
  let Fs := Expr.head ⟨"rubi1", "FresnelS"⟩ (.args [mul m R])
  let Gp := add (mul lp Fc) (mul lm Fs)
  let Gq := add (mul lm Fc) (neg (mul lp Fs))
  let w := mul p (inv x)
  let result := if order = 0 then add (mul x R) (mul w (mul (mul (mul c (inv d)) (inv m)) Gp))
    else if order = 1 then mul w (mul (mul (mul (inv d) (inv b)) (inv m)) Gq)
    else mul w (add (mul (neg (mul (inv d) (inv b))) (mul q (inv R)))
      (mul (mul (mul (mul c (inv d)) (mul (inv b) (inv b))) (inv m)) Gp))
  { r with
    id := id
    legacyId := none
    result := result
    conditions := r.conditions ++ [.ne d (.int 0), .gt (.int 0) (mul c b)] }

private theorem scale_facts (c b : ℝ) (hb : c * b < 0) :
    0 < -c * (b⁻¹ * Real.pi⁻¹) ∧ b ≠ 0 := by
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hb.ne
  have h : -c * (b⁻¹ * Real.pi⁻¹) = -(c * b) * (b ^ 2)⁻¹ * Real.pi⁻¹ := by field_simp
  rw [h]
  exact ⟨mul_pos (mul_pos (neg_pos.mpr hb) (inv_pos.mpr (sq_pos_of_ne_zero hb0))) (inv_pos.mpr Real.pi_pos), hb0⟩

/-- The real Fresnel primitive when `c b < 0`. -/
def rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale : CalculusRule :=
  Section05_01_06.negativeScaleFresnel rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted "integration.rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale" 0

noncomputable def rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads : List HeadSemantics := rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads

theorem rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale_holds_real : rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsForAllExponentsWithHeads rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads .real := by
  refine ⟨by simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.fresnelS, Heads.fresnelC], fun E hE => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let C := HalfPowerDerivativeLaws.real E
  let K := PowerDerivativeLaws.realWithHeads E
  have hS := FresnelSHeadHasItsMeaning.real (E := E) (by simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE
  have hC := FresnelCHeadHasItsMeaning.real (E := E) (by simp [rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale, Section05_01_06.negativeScaleFresnel, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule009SqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    hS.head, hS.dom, hC.head, hC.dom, h02, K.pow_neg_one, K.pow_two, pow_four_eq K, (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hd, hs⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨hm, hb⟩ := scale_facts c b hs
  have hπ : I.pi ≠ 0 := C.sign.pi_ne
  have hscale : I.rootDefined (-(c * (b⁻¹ * I.pi⁻¹))) 2 := by
    rw [← neg_mul]
    exact (C.root_pos _ hm).1
  let m := I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2
  have hm0 : m ≠ 0 := C.inv.root_ne_zero hscale (by rw [← neg_mul]; exact hm.ne')
  have hm2 : I.pi * m ^ 2 = -c * b⁻¹ := by
    dsimp only [m]
    rw [C.inv.root_sq _ hscale]
    field_simp [hπ, hb]
  obtain ⟨⟨ha, hr⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  have hu := H.linear_in_angle_ne_zero C hb h02 hr
  have hR0 := C.inv.root_ne_zero hr.self_of_nhds hu
  have hx := hv.mono fun v h => Or.inl (b := (PowerExtension.realWithHeads E).powDefined v (-1)) h
  have hR := H.hasDerivAt_root_linear C hr.self_of_nhds hu
  have hc' : (-c) ^ 2 = 1 := by simpa only [neg_sq] using hc
  obtain ⟨dC, ds⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear hS hC hb hc' hm2 hR (C.inv.root_sq _ hr.self_of_nhds)
  have dS := ds.fun_neg
  simp only [neg_mul, mul_neg, neg_neg] at dS
  obtain ⟨dP, dQ⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc dC dS
  refine ⟨?_, ?_⟩
  · repeat' first
      | exact ha
      | exact hr
      | exact hx
      | exact hscale
      | exact Or.inl hb
      | exact Or.inl hd
      | exact Or.inl hπ
      | exact Or.inl hm0
      | apply And.intro
  have h := H.hasDerivAt_antiderivative_root (g := c * d⁻¹) hR
    (hasDerivAt_const_mul_of_factorization (l := c * d⁻¹ * m⁻¹) dP (by rw [mul_assoc, inv_mul_cancel₀ hm0, mul_one]))
    (by field_simp; linear_combination -hc)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  dsimp only [m]
  ring

/-- The real Fresnel primitive when `c b < 0`. -/
def rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale : CalculusRule :=
  Section05_01_06.negativeScaleFresnel rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted "integration.rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale" 1

noncomputable def rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads : List HeadSemantics := rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads

theorem rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale_holds_real : rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsForAllExponentsWithHeads rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads .real := by
  refine ⟨by simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.fresnelS, Heads.fresnelC], fun E hE => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let C := HalfPowerDerivativeLaws.real E
  let K := PowerDerivativeLaws.realWithHeads E
  have hS := FresnelSHeadHasItsMeaning.real (E := E) (by simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE
  have hC := FresnelCHeadHasItsMeaning.real (E := E) (by simp [rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale, Section05_01_06.negativeScaleFresnel, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule017OneOverSqrtOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    hS.head, hS.dom, hC.head, hC.dom, h02, K.pow_neg_one, K.pow_two, pow_four_eq K, (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hd, hs⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨hm, hb⟩ := scale_facts c b hs
  have hπ : I.pi ≠ 0 := C.sign.pi_ne
  have hscale : I.rootDefined (-(c * (b⁻¹ * I.pi⁻¹))) 2 := by
    rw [← neg_mul]
    exact (C.root_pos _ hm).1
  let m := I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2
  have hm0 : m ≠ 0 := C.inv.root_ne_zero hscale (by rw [← neg_mul]; exact hm.ne')
  have hm2 : I.pi * m ^ 2 = -c * b⁻¹ := by
    dsimp only [m]
    rw [C.inv.root_sq _ hscale]
    field_simp [hπ, hb]
  obtain ⟨⟨⟨ha, hr⟩, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  have hu := H.linear_in_angle_ne_zero C hb h02 hr
  have hR0 := C.inv.root_ne_zero hr.self_of_nhds hu
  have hx := hv.mono fun v h => Or.inl (b := (PowerExtension.realWithHeads E).powDefined v (-1)) h
  have hR := H.hasDerivAt_root_linear C hr.self_of_nhds hu
  have hc' : (-c) ^ 2 = 1 := by simpa only [neg_sq] using hc
  obtain ⟨dC, ds⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear hS hC hb hc' hm2 hR (C.inv.root_sq _ hr.self_of_nhds)
  have dS := ds.fun_neg
  simp only [neg_mul, mul_neg, neg_neg] at dS
  obtain ⟨dP, dQ⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc dC dS
  refine ⟨?_, ?_⟩
  · repeat' first
      | exact ha
      | exact hr
      | exact hx
      | exact hscale
      | exact Or.inl hb
      | exact Or.inl hd
      | exact Or.inl hπ
      | exact Or.inl hm0
      | apply And.intro
  have h := H.hasDerivAt_antiderivative_inv_root C (g := d⁻¹ * b⁻¹) hR0
    (hasDerivAt_const_mul_of_factorization (l := d⁻¹ * b⁻¹ * m⁻¹) dQ (by rw [mul_assoc, inv_mul_cancel₀ hm0, mul_one]))
    (by field_simp)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  dsimp only [m]
  ring

/-- The real Fresnel primitive when `c b < 0`. -/
def rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale : CalculusRule :=
  Section05_01_06.negativeScaleFresnel rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted "integration.rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale" 2

noncomputable def rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads : List HeadSemantics := rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads

theorem rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale_holds_real : rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.HoldsForAllExponentsWithHeads rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads .real := by
  refine ⟨by simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.fresnelS, Heads.fresnelC], fun E hE => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let C := HalfPowerDerivativeLaws.real E
  let K := PowerDerivativeLaws.realWithHeads E
  have hS := FresnelSHeadHasItsMeaning.real (E := E) (by simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE
  have hC := FresnelCHeadHasItsMeaning.real (E := E) (by simp [rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale.heads, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]) hE
  refine ⟨excludedPointsAreIsolated_var, antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_⟩
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormWithNegativeRealScale, Section05_01_06.negativeScaleFresnel, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule020OneOverThreeHalvesPowerOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    hS.head, hS.dom, hC.head, hC.dom, h02, K.pow_neg_one, K.pow_two, pow_four_eq K, (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hd, hs⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨hm, hb⟩ := scale_facts c b hs
  have hπ : I.pi ≠ 0 := C.sign.pi_ne
  have hscale : I.rootDefined (-(c * (b⁻¹ * I.pi⁻¹))) 2 := by
    rw [← neg_mul]
    exact (C.root_pos _ hm).1
  let m := I.root (-(c * (b⁻¹ * I.pi⁻¹))) 2
  have hm0 : m ≠ 0 := C.inv.root_ne_zero hscale (by rw [← neg_mul]; exact hm.ne')
  have hm2 : I.pi * m ^ 2 = -c * b⁻¹ := by
    dsimp only [m]
    rw [C.inv.root_sq _ hscale]
    field_simp [hπ, hb]
  obtain ⟨⟨⟨ha, hp⟩, hi⟩, hv⟩ := hF
  have hr3 := hp.mono fun v h => C.three_half _ (h.resolve_left fun ⟨n, h, _⟩ => C.not_int n h)
  have hr := hr3.mono fun _ h => h.1
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  have hu := H.linear_in_angle_ne_zero C hb h02 hr
  have hR0 := C.inv.root_ne_zero hr.self_of_nhds hu
  have hx := hv.mono fun v h => Or.inl (b := (PowerExtension.realWithHeads E).powDefined v (-1)) h
  have hnearR := (H.hasDerivAt_root_linear C hr.self_of_nhds hu).continuousAt.eventually_ne hR0
  have hR := H.hasDerivAt_root_linear C hr.self_of_nhds hu
  have hc' : (-c) ^ 2 = 1 := by simpa only [neg_sq] using hc
  obtain ⟨dC, ds⟩ := C.hasDerivAt_fresnelC_fresnelS_root_linear hS hC hb hc' hm2 hR (C.inv.root_sq _ hr.self_of_nhds)
  have dS := ds.fun_neg
  simp only [neg_mul, mul_neg, neg_neg] at dS
  obtain ⟨dP, dQ⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc dC dS
  refine ⟨?_, ?_⟩
  · repeat' first
      | exact ha
      | exact hr
      | exact hx
      | exact hscale
      | exact Or.inl hb
      | exact Or.inl hd
      | exact Or.inl hπ
      | exact Or.inl hm0
      | exact hnearR.mono (fun _ h => Or.inl h)
      | apply And.intro
  have h := H.hasDerivAt_antiderivative_inv_three_halves C (g := c * d⁻¹ * (b⁻¹ * b⁻¹))
    (h := -(d⁻¹ * b⁻¹)) hb hr.self_of_nhds hu
    (hasDerivAt_const_mul_of_factorization (l := c * d⁻¹ * (b⁻¹ * b⁻¹) * m⁻¹) dP
      (by rw [mul_assoc, inv_mul_cancel₀ hm0, mul_one]))
    (by field_simp) (by field_simp)
  rw [← hr3.self_of_nhds.2] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
  dsimp only [m]
  ring

end OSR.Rubi
