module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules008To052
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.SlitRoots
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! # An elliptic chart for a quotient of quadratic roots with complex slopes. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

/-- The two radicands constrain the amplitude, without a test on `d/c`. -/
def rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign : CalculusRule := { rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.int 0) (.var "a"), .gt (.var "c") (.int 0)] }

/-- The closed form uses the incomplete elliptic integral of the second kind. -/
def rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign.heads : List HeadSemantics := [Heads.ellipticE]

/-- RUBI 1.1.2.3 #61, in any interpretation with these laws. -/
theorem rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign_holds_of_laws [CompleteSpace 𝕜] [CharZero 𝕜] (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P)
    (C : EllipticIntegralDerivativeLaws I F E DF DE) (S : PositivityLaws I) (T : BranchCutPointLaws I) (rd : EllipticEHeadHasItsMeaning I E DE)
      (Rs : SqrtOneSubDivLaw I)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 →
      HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign.conditions rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign.body rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign.result := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign, rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom, K.pow_neg_one,
      K.pow_two]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hab, ha, hc⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  have b0 : b ≠ 0 := fun h => T.neg _ ha (by simpa [h] using h1.self_of_nhds)
  have c0 := (R.pos _ hc).2
  have two := (R.pos 2 T.two_pos).2
  have na := R.neg_pos _ ha
  have a0 : a ≠ 0 := neg_ne_zero.1 (R.pos _ na).2
  have hac := S.mul _ _ na (S.inv _ hc)
  have h2c := S.mul _ _ T.two_pos hc
  have eA : ∀ v, a + b * v ^ 2 = -a * c⁻¹ * (c + d * v ^ 2 - 2 * c) := fun v => by
    field_simp; linear_combination v ^ 2 * hab
  have h : ∀ᶠ v in 𝓝 t, v ≠ 0 ∧ SquareRootDefinedAndNonzero I (c + d * v ^ 2) ∧ SquareRootDefinedAndNonzero I (d * v ^ 2) ∧
      SquareRootDefinedAndNonzero I (c + d * v ^ 2 - 2 * c) ∧ I.root (a + b * v ^ 2) 2 =
        I.root (-a * c⁻¹) 2 * I.root (c + d * v ^ 2 - 2 * c) 2 := by
    filter_upwards [h1.eventually_nhds, h2, h3] with v g1 g2 g3
    have v0 : v ≠ 0 := by
      rintro rfl
      exact T.neg _ ha (by simpa using g1.self_of_nhds)
    have gA : SquareRootDefinedAndNonzero I (a + b * v ^ 2) := ⟨g1.self_of_nhds,
      R.radicand_ne (f := fun v => a + b * v ^ 2) (f' := b * (2 * v))
        ((((hasStrictDerivAt_id v).fun_pow 2).const_mul b).const_add a |>.congr_deriv (by simp))
        (mul_ne_zero b0 (mul_ne_zero two v0)) g1⟩
    obtain ⟨g4, g5⟩ := SquareRootDefinedAndNonzero.of_pos_mul R hac (eA v) gA
    refine ⟨v0, .of_root_ne_zero R g2 (K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using g3)), ?_, g4, g5⟩
    have := T.add _ _ hc g4
    rwa [show c + d * v ^ 2 - 2 * c + c = d * v ^ 2 by ring] at this
  have qc := R.sq _ (R.pos _ h2c).1
  have hw : ∀ v, SquareRootDefinedAndNonzero I (c + d * v ^ 2) →
      (I.root (2 * c) 2 * (I.root (c + d * v ^ 2) 2)⁻¹) ^ 2 = 2 * c * (c + d * v ^ 2)⁻¹ :=
    fun v hv => by rw [mul_pow, inv_pow, qc, R.sq _ hv.1]
  have o1 := h.mono fun v hv => Rs _ _ h2c hv.2.1 hv.2.2.2.1
  have o2 := h.mono fun v hv => Rs _ c hc hv.2.1 (by rw [add_sub_cancel_left]; exact hv.2.2.1)
  obtain ⟨t0, hC, hD, hU, hA⟩ := h.self_of_nhds
  have dC : HasDerivAt (fun v => c + d * v ^ 2) (2 * d * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul d).const_add c).congr_deriv (by simp; ring)
  have dA : HasDerivAt (fun v => a + b * v ^ 2) (2 * b * t) t :=
    ((((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a).congr_deriv (by simp; ring)
  have dD : HasDerivAt (fun v => d * v ^ 2) (2 * d * t) t :=
    (((hasDerivAt_id' t).fun_pow 2).const_mul d).congr_deriv (by simp; ring)
  have n1 := hC.ne R
  have n2 := hU.ne R
  have n3 := hD.ne R
  have n4 := (SquareRootDefinedAndNonzero.of_pos R hac).ne R
  have hA' : SquareRootDefinedAndNonzero I (a + b * t ^ 2) := by rw [eA]; exact (SquareRootDefinedAndNonzero.mul R S hac hU).1
  have rC : HasDerivAt (fun v => I.root (c + d * v ^ 2) 2)
      (2⁻¹ * (I.root (c + d * t ^ 2) 2)⁻¹ * (2 * d * t)) t := by
    have := (Rt _ hC.1 hC.2).comp t dC
    exact this
  have rA : HasDerivAt (fun v => I.root (a + b * v ^ 2) 2)
      (2⁻¹ * (I.root (a + b * t ^ 2) 2)⁻¹ * (2 * b * t)) t := by
    have := (Rt _ hA'.1 hA'.2).comp t dA
    exact this
  have rD : HasDerivAt (fun v => I.root (d * v ^ 2) 2)
      (2⁻¹ * (I.root (d * t ^ 2) 2)⁻¹ * (2 * d * t)) t := by
    have := (Rt _ hD.1 hD.2).comp t dD
    exact this
  have e2 : ∀ v, 1 - 2⁻¹ * (2 * c * (c + d * v ^ 2)⁻¹) = 1 - c * (c + d * v ^ 2)⁻¹ := fun v => by
    rw [mul_assoc, inv_mul_cancel_left₀ two]
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticE_of_arcsin (m := 2⁻¹) ((h.and o1).mono fun v hv => by
    rw [hw v hv.1.2.1]; exact hv.2.1) ((h.and o2).mono fun v hv => by
    rw [hw v hv.1.2.1, e2]; exact hv.2.1) ((rC.fun_inv n1).const_mul (I.root (2 * c) 2))
  have h2a : I.lt 0 (-(2 * a)) := by
    rw [show -(2 * a) = 2 * -a by ring]; exact S.mul _ _ T.two_pos na
  refine ⟨⟨⟨h1, h2, h3⟩, ⟨(R.pos _ h2a).1, h.mono fun v hv => hv.2.2.1.1,
    h.mono fun v hv => .inl (hv.2.2.1.ne R)⟩, ⟨⟨(R.pos _ h2c).1, h2, h3⟩, g1⟩, g2⟩,
    ((((hasDerivAt_id' t).fun_mul rA).fun_mul (rC.fun_inv n1)).fun_add
      ((((hasDerivAt_id' t).const_mul (I.root (-(2 * a)) 2)).fun_mul (rD.fun_inv n3)).fun_mul
        g3)).congr_deriv ?_⟩
  have e3 : I.root (-(2 * a)) 2 = I.root (-a * c⁻¹) 2 * I.root (2 * c) 2 := by
    rw [← root_mul_eq_of_pos R S hac h2c]; congr 1; field_simp
  rw [hw t hC, e2, o1.self_of_nhds.2, o2.self_of_nhds.2, add_sub_cancel_left, e3]
  have sC := R.sq _ hC.1
  have sD := R.sq _ hD.1
  have sA := R.sq _ hA'.1
  have sU := R.sq _ hU.1
  have sa := R.sq _ (R.pos _ hac).1
  rw [hA] at sA ⊢
  generalize I.root (c + d * t ^ 2) 2 = X at *
  generalize I.root (d * t ^ 2) 2 = Y at *
  generalize I.root (c + d * t ^ 2 - 2 * c) 2 = U at *
  generalize I.root (-a * c⁻¹) 2 = k at *
  generalize I.root (2 * c) 2 = l at *
  have sa' : k ^ 2 * c = -a := by rw [sa]; field_simp
  have hb : b = k ^ 2 * d := by
    have : c * (b - k ^ 2 * d) = 0 := by linear_combination hab - d * sa'
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left c0)
  have eE : k * l * 1 * Y⁻¹ + k * l * t * (-(2⁻¹ * Y⁻¹ * (2 * d * t)) / Y ^ 2) = 0 := by
    field_simp
    linear_combination k * l * sD
  rw [eE, zero_mul, zero_add, hb]
  field_simp
  linear_combination d * t ^ 2 * (sC - sU - qc)

/-- RUBI 1.1.2.3 #61, over ℂ. -/
theorem rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign.heads rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign .complex := .of_off_all_cuts (by decide) <|
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E) (PositivityLaws.complex E) (BranchCutPointLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE) (SqrtOneSubDivLaw.complex E) InverseFunctionDerivativeLaws.complex.root⟩

/-- The slope can be nonreal. -/
theorem rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign_instance :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "b" ∨ k = "d" then Complex.I else 1
    AllConditionsHold .complex .complex env rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign.conditions ∧ TermIsDefined .complex .complex env rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign.body := by
  norm_num [rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithoutSlopeSign, rubi01_01_02_03Rule049SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Complex.add_re, Complex.add_im, ComplexFunctions.sqrt, Complex.cpow_ne_zero_iff,
    intValue?_two_complex, ← Complex.inv_def]
  intro h
  simpa using congrArg Complex.re h

/-- Choose the arccos scale on its principal-root domain, not just for a negative real slope. -/
def rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale : CalculusRule := { rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale"
  conditions := .ne (.app2 .root (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1))))) (.int 2)) (.int 0) ::
    rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm.conditions.drop 1 }

/-- The inherited elliptic integral. -/
def rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale.heads : List HeadSemantics := [Heads.ellipticE]

theorem rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdE : EllipticEHeadHasItsMeaning I E DE)
    (hm : ∀ env, (∀ c ∈ rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale.conditions, ConditionHoldsWithPowers I P env c) → EllipticEDefinedWhereIntegrandDefined I DE (env "b" * env "c" * (env "b" * env "c" + -(env "a" * env "d"))⁻¹)) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale.conditions rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale.body rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale.result := by
  intro env hcs t hF
  replace hm := hm env hcs
  simp [rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale, rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, Int.reduceNeg, neg_one_mul, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨⟨⟨hc0', hq1⟩, hq0⟩, hc, ⟨-, ha⟩⟩ := hcs
  have hq2 := R.sq _ hq1
  have hd0 : d ≠ 0 := fun h => (pow_ne_zero 2 hq0) (by simpa [h] using hq2)
  generalize I.root (-(d * c⁻¹)) 2 = q at *
  obtain ⟨hc1, hc0⟩ := R.pos _ hc
  have hc2 := R.root_ne_zero hc1 hc0
  obtain ⟨ha1, ha0⟩ := R.pos _ ha
  have ha2 := R.root_ne_zero ha1 ha0
  have hr : ∀ v, c + d * v ^ 2 = c * (1 - (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have hm0 : b * c + -(a * d) ≠ 0 := fun h => ha0 (by
    field_simp
    linear_combination -h)
  have hs : ∀ v, a + b * v ^ 2 = (a + -(b * c * d⁻¹)) * (1 - (b * c * (b * c + -(a * d))⁻¹) * (1 - (q * v) ^ 2)) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  obtain ⟨h2, h1, h0⟩ := hF
  have n1 : ∀ᶠ v in 𝓝 t, I.root (c + d * v ^ 2) 2 ≠ 0 := h0.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticE_arccos R (t := t) (r := fun v => c + d * v ^ 2) (s := fun v => a + b * v ^ 2)
    hc ha hq0 hm hr hs h1 n1 h2
  refine ⟨⟨⟨⟨Or.inl hd0, ha1⟩, ⟨hc1, Or.inl hc0, hq1⟩, Or.inl ⟨hc2, hq0⟩⟩,
    ⟨⟨⟨Or.inl hc0, hq1⟩, g1⟩, Or.inl hm0⟩, g2⟩,
    (g3.const_mul (I.root (a + -(b * c * d⁻¹)) 2 * (q⁻¹ * (I.root c 2)⁻¹))).fun_neg.congr_deriv ?_⟩
  have := n1.self_of_nhds
  generalize I.root (a + -(b * c * d⁻¹)) 2 = A at *
  field_simp

theorem rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale.heads rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale .complex :=
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE)
    (fun _ _ => ellipticEDefinedWhereIntegrandDefined_complex _)⟩

/-- The slope `i/2` is not negative real. -/
theorem rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale_instance :
    let env : String → ℂ := fun k => if k = "a" then 4 else if k = "c" then 2 else if k = "x" then 0 else Complex.I
    AllConditionsHold .complex .complex env rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale.conditions ∧ TermIsDefined .complex .complex env rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale.body := by
  norm_num [rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedFormWithDefinedAmplitudeScale, rubi01_01_02_03Rule052SqrtQuadraticBinomialOverSqrtQuadraticBinomialClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.complex, PowerExtension.complex, Complex.I_mul_I,
    Complex.mem_slitPlane_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    ComplexFunctions.sqrt, Complex.cpow_ne_zero_iff, intValue?_two_complex, intValue?_neg_one_complex,
    ← Complex.inv_def, Complex.inv_I]

end OSR.Rubi
