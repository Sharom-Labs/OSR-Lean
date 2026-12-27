module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_03.StatedRules011To081
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {GE : 𝕜 → 𝕜}

theorem rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I
    P) (Q : SquareRootLaws I) (S : SignSymmetryLaws I) (hE : ErfHeadHasItsMeaning I GE) :
    AntiderivativeHoldsForAllExponents I P "x" rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.conditions rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.body
        rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.result := by
  intro env hcs t hF
  simp [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head,
    hE.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hd, h1, hRt⟩ := hcs
  have hr : I.rootDefined (-(b * I.ln F)) 2 := by tauto
  have hr0 : I.root (-(b * I.ln F)) 2 ≠ 0 := by tauto
  have hl' : I.lnDefined F := by tauto
  have hb : b ≠ 0 := fun h => hr0 (pow_eq_zero_iff two_ne_zero |>.1 ((Q.sq _ hr).trans (by simp [h])))
  obtain ⟨hl, hX⟩ := B.lnDefined_of_exponent_second_deriv_ne_zero (q := fun v => a + b * (c + d * v) ^ 2)
    (r := fun v => 2 * b * d * (c + d * v)) (t := t)
    (.of_forall fun v => ((((hasDerivAt_const_add_const_mul_id c d v).fun_pow 2).const_mul b).const_add
        a).congr_deriv
      (by push_cast; ring)) ((hasDerivAt_const_add_const_mul_id c d t).const_mul _) (by simp [hb, hd]) hF
  have hsq := Q.sq _ hr
  have hA := (hX a).1
  have hpi := S.rootPi
  have hpi0 := S.rootPi_ne
  refine ⟨by from_hyps, ?_⟩
  have H := hE.comp ((hasDerivAt_const_add_const_mul_id c d t).mul_const (I.root (-(b * I.ln F)) 2))
  refine ((H.const_mul _).mul_const _).congr_deriv ?_
  have hE' : I.exp (I.ln F * (a + b * (c + d * t) ^ 2)) = I.exp (I.ln F * a) *
      (I.exp (((c + d * t) * I.root (-(b * I.ln F)) 2) ^ 2))⁻¹ := by
    rw [← C.exp_neg, ← C.exp_add]
    congr 1
    linear_combination (c + d * t) ^ 2 * hsq
  rw [(hX _).2, (hX _).2, hE']
  have h2 := C.exp_ne (((c + d * t) * I.root (-(b * I.ln F)) 2) ^ 2)
  generalize I.exp (((c + d * t) * I.root (-(b * I.ln F)) 2) ^ 2) = v at *
  generalize I.root (-(b * I.ln F)) 2 = r at *
  field_simp

theorem rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.heads
    rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.heads, Heads.erf],
    fun E hE => rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
        (ExponentialBaseLaws.real E) (SquareRootLaws.real E) (SignSymmetryLaws.real E)
      (ErfHeadHasItsMeaning.real (by simp [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.heads]) hE)⟩

theorem rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.heads
    rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.heads, Heads.erf],
    fun E hE => rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
        (ExponentialBaseLaws.complex E) (SquareRootLaws.complex E) (SignSymmetryLaws.complex E)
      (ErfHeadHasItsMeaning.complex (by simp [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficientsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.withConstantsOffCut with id := "integration.rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficientsWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficientsWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficientsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.heads

theorem rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficientsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficientsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficientsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients.heads] <;> decide) rubi02_03Rule011ExpOfQuadraticBinomialInLinearClosedFormAnyCoefficients_holds_off_all_cuts

theorem rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I
    P) (Q : SquareRootLaws I) (S : SignSymmetryLaws I) (hE : ErfHeadHasItsMeaning I GE) :
    AntiderivativeHoldsForAllExponents I P "x" rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients.conditions rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients.body
        rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients.result := by
  intro env hcs t hF
  simp [rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hE.head,
    hE.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b at *
  obtain ⟨hb, h1, hRa, hRb⟩ := hcs
  have hr : I.rootDefined (-(b * I.ln F)) 2 := by tauto
  have hr0 : I.root (-(b * I.ln F)) 2 ≠ 0 := by tauto
  have hs : I.rootDefined (-(a * I.ln F)) 2 := by tauto
  have hs0 : I.root (-(a * I.ln F)) 2 ≠ 0 := by tauto
  have hl' : I.lnDefined F := by tauto
  have h2' : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain ⟨hF1, hF2⟩ := hF
  have ht : ∀ᶠ x in 𝓝 t, x ≠ 0 := hF1.mono fun x h => h.elim id fun h h0 =>
    K.ne_zero _ _ h (by simp [h0])
  have ht0 := ht.self_of_nhds
  have ht' : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := ht.mono fun _ => .inl
  simp only [K.pow_ofNat] at hF2 ⊢
  have hq : ∀ v ≠ 0, HasDerivAt (fun v => (a + b * v ^ 4) * (v ^ 2)⁻¹)
      (2 * b * v - 2 * a * (v ^ 3)⁻¹) v := fun v hv => by
    refine ((((hasDerivAt_pow 4 v).const_mul b).const_add a).fun_mul
      ((hasDerivAt_pow 2 v).fun_inv (pow_ne_zero 2 hv))).congr_deriv ?_
    push_cast
    field_simp
    ring
  obtain ⟨hl, hX⟩ := (B.rigid F _ t (hq t ht0).continuousAt hF2).resolve_left fun hc => hb (by
    have e1 : ∀ᶠ v in 𝓝 t, b * v ^ 4 = a := by
      filter_upwards [hc.eventually_nhds, ht] with v h h0
      have := (hq v h0).unique ((hasDerivAt_const v _).congr_of_eventuallyEq h)
      field_simp at this
      linear_combination (1 / 2 : 𝕜) * this
    have e2 := (((hasDerivAt_pow 4 t).const_mul b).congr_of_eventuallyEq
      (e1.mono fun v h => h.symm)).unique (hasDerivAt_const t a)
    simpa [ht0] using e2)
  have hr2 := Q.sq _ hr
  have hs2 := Q.sq _ hs
  have hpi := S.rootPi
  have hpi0 := S.rootPi_ne
  generalize I.root (-(a * I.ln F)) 2 = p at *
  generalize I.root (-(b * I.ln F)) 2 = q at *
  refine ⟨by from_hyps, ?_⟩
  have H1 := hE.comp (((hasDerivAt_add_mul_sq (a := p) (b := q) (t := t))).fun_mul (hasDerivAt_inv ht0))
  have H2 := hE.comp ((((hasDerivAt_pow 2 t).const_mul q).fun_neg.const_add p).fun_mul
    (hasDerivAt_inv ht0))
  refine (((H1.const_mul _).mul_const _).fun_add ((H2.const_mul _).mul_const _).fun_neg).congr_deriv
      ?_
  have hE1 : I.exp (I.ln F * ((a + b * t ^ 4) * (t ^ 2)⁻¹)) = I.exp (2 * p * q) *
      (I.exp (((p + q * t ^ 2) * t⁻¹) ^ 2))⁻¹ := by
    rw [← C.exp_neg, ← C.exp_add]
    congr 1
    field_simp
    linear_combination hs2 + t ^ 4 * hr2
  have hE2 : I.exp (I.ln F * ((a + b * t ^ 4) * (t ^ 2)⁻¹)) = I.exp (-(2 * p * q)) *
      (I.exp (((p + -(q * t ^ 2)) * t⁻¹) ^ 2))⁻¹ := by
    rw [← C.exp_neg, ← C.exp_add]
    congr 1
    field_simp
    linear_combination hs2 + t ^ 4 * hr2
  rw [(hX _).2]
  have p1 := C.exp_ne (((p + q * t ^ 2) * t⁻¹) ^ 2)
  have p2 := C.exp_ne (((p + -(q * t ^ 2)) * t⁻¹) ^ 2)
  generalize I.exp (((p + q * t ^ 2) * t⁻¹) ^ 2) = v1 at *
  generalize I.exp (((p + -(q * t ^ 2)) * t⁻¹) ^ 2) = v2 at *
  generalize I.exp (I.ln F * ((a + b * t ^ 4) * (t ^ 2)⁻¹)) = v3 at *
  have hE1' : I.exp (2 * p * q) = v3 * v1 := by rw [hE1]; field_simp
  have hE2' : I.exp (-(2 * p * q)) = v3 * v2 := by rw [hE2]; field_simp
  rw [hE1', hE2']
  push_cast
  field_simp
  ring

theorem rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients.heads
    rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients.heads, Heads.erf],
    fun E hE => rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E)
        (ExponentialBaseLaws.real E) (SquareRootLaws.real E) (SignSymmetryLaws.real E)
      (ErfHeadHasItsMeaning.real (by simp [rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients.heads]) hE)⟩

theorem rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients.heads
    rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients.heads, Heads.erf],
    fun E hE => rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
        (ExponentialBaseLaws.complex E) (SquareRootLaws.complex E) (SignSymmetryLaws.complex E)
      (ErfHeadHasItsMeaning.complex (by simp [rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficientsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients.withConstantsOffCut with id := "integration.rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficientsWithConstantsOffCut" }

/-- The heads of `rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficientsWithConstantsOffCut`. -/
noncomputable def rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficientsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients.heads

theorem rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficientsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficientsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficientsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients.heads] <;> decide) rubi02_03Rule081ExpOfQuotientOfQuarticBinomialByXSquaredClosedFormAnyCoefficients_holds_off_all_cuts

end OSR.Rubi
