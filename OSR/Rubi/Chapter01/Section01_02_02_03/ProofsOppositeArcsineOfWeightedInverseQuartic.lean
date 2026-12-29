module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
public import OSR.Toolkit.EllipticSingleArctanQuartic
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticLinearArcsineQuartic
import OSR.Toolkit.PrincipalListedCuts
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! The linear-arcsine inverse quartic off the cuts of its two normalized factors. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the printed form where both normalized quartic factors avoid their cuts. -/
def rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnComplexArcsinChart : CalculusRule :=
  { rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate with
    id := "integration.rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnComplexArcsinChart"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:83"
    offCutComplex := [quarticArctanCut false, quarticArctanCut true]
    conditions := [.ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (quarticArctanCoefficient true)) (.pow (.app2 .mul (.int 2) (.var "a")) (.int (-1)))) (.int 2)) (.int 0),
      .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))))) (.int 0)] }

def rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnComplexArcsinChart.heads : List HeadSemantics := rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate.heads

private theorem complex_pow4 (E : HeadInterpretation ℂ) (u : ℂ) :
    (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
  simpa using PowerDerivativeLaws.pow_int (PowerDerivativeLaws.complexWithHeads E) u (4 : ℤ)

theorem rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnComplexArcsinChart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnComplexArcsinChart.heads rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnComplexArcsinChart .complex := by
  let r := rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnComplexArcsinChart
  refine ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => ⟨?_, ?_, ?_⟩⟩
  · intro _ env hc t hF
    apply principal_cuts_of_linear_arcsine_quartic E env ?_ hF
    simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
  · intro env hc t hF e he
    exact False.elim (List.not_mem_nil he)
  · change r.HoldsOnDomain _ _ (HasValueOffCuts _ _ .complex ["x"])
      (ConditionHoldsWithPrincipalValues _ _ .complex) (undefinedOnBranchCutsOf r.body r.offCutComplex)
    change ∀ env, (∀ c ∈ r.conditions, _) → ∀ t, (∀ᶠ v in 𝓝 t, _) → _
    intro env hc t h
    have hl := h.mono fun _ hv => hasValueOffCuts_listed (es := r.offCutComplex) (by decide) hv
    have hF := hl.mono fun _ hv => hv.1
    have hC := hl.mono fun _ hv e hm => (hv.2 e hm).2
    have K := PowerDerivativeLaws.complexWithHeads E
    have R := EllipticRadicandLaws.complex E
    have H := EllipticEHeadHasItsMeaning.complex hE
    have hv := H.val
    have hd := H.dom
    simp [rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnComplexArcsinChart, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, PrincipalDomain.complex,
      evalWithPowers, evalArgumentsWithPowers, hv, hd, r, evalWithPowers_undefinedOnBranchCutsOf, K.pow_neg_one, K.pow_two, complex_pow4, quarticArctanCoefficient, quarticArctanDiscriminant] at hc hF hC ⊢
    simp [quarticArctanCut, quarticArctanFactor, quarticArctanCoefficient, quarticArctanDiscriminant,
      evalWithPowers, K.pow_neg_one, K.pow_two] at hC
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    obtain ⟨ha, hc0, hpos, hrel⟩ := hc
    let I := FieldInterpretation.complex.withHeadInterpretation E
    have hsq (z : ℂ) : I.root z 2 ^ 2 = z := Complex.cpow_ofNat_inv_pow z 2
    have hs2 := hsq (b ^ 2 + -(4 * a * c))
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -(4 * a * c)) 2 = s at *
    let w := -s
    have hsw : s = -w := by simp [w]
    rw [hsw] at hpos hC ⊢
    have hw2 : w ^ 2 = b ^ 2 + -(4 * a * c) := by simpa [w] using hs2
    have hqarg : (-w + -b) * (a⁻¹ * 2⁻¹) = -((b + w) * (a⁻¹ * 2⁻¹)) := by ring
    rw [hqarg] at hpos
    have hq0 := hpos.2
    have hq2 := hsq (-((b + w) * (a⁻¹ * 2⁻¹)))
    obtain ⟨hbs, hb, hcf, hm⟩ :=
      linear_arcsine_quartic_coefficients_of_root ha hw2 hq2 hq0
    generalize hq' : (FieldInterpretation.complex.withHeadInterpretation E).root (-((b + w) * (a⁻¹ * 2⁻¹))) 2 = q at *
    let r := -((b + -w) * (a⁻¹ * 2⁻¹))
    let A := fun x : ℂ => a + b * x ^ 2 + c * x ^ 4
    let U := fun x : ℂ => 1 - (q * x) ^ 2
    let V := fun x : ℂ => 1 - r * x ^ 2
    have hU x : 1 + (b + w) * x ^ 2 * (a⁻¹ * 2⁻¹) = U x := by
      dsimp [U]; rw [mul_pow, hq2]; ring
    have hV x : 1 + (b + -w) * x ^ 2 * (a⁻¹ * 2⁻¹) = V x := by dsimp [V, r]; ring
    have hfac x : A x = a * U x * V x := by dsimp [A, U, V]; rw [hb, hcf]; ring
    have hS : ∀ᶠ x in 𝓝 t, U x ∈ Complex.slitPlane ∧ V x ∈ Complex.slitPlane := by
      filter_upwards [hC.2, hC.1] with x hx hy
      simp only [neg_neg] at hx hy
      constructor
      · rwa [← hU, show 1 + (b + w) * x ^ 2 * (a⁻¹ * 2⁻¹) = (2*a + (b+w)*x^2)*(a⁻¹*2⁻¹) by field_simp [ha]]
      · rwa [← hV, show 1 + (b + -w) * x ^ 2 * (a⁻¹ * 2⁻¹) = (2*a + (b + -w)*x^2)*(a⁻¹*2⁻¹) by field_simp [ha]]
    have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
      filter_upwards [hF.1, hF.2] with x hx hy
      exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
        (.of_root_ne_zero R hx (K.ne_zero_of_ne_zero_or_powDefined_neg_one hy))
    have key (x : ℂ) (ha' : A x ∈ Complex.slitPlane) (hx : U x ∈ Complex.slitPlane ∧ V x ∈ Complex.slitPlane) :=
      hasDerivAt_elliptic_linear_arcsine_quartic ha hq0 hx.1 hx.2 ((hfac x) ▸ ha')
    have arcs := (hA.and hS).mono fun x hx => (key x hx.1 hx.2).1.self_of_nhds
    have dom := (hA.and hS).mono fun x hx => (key x hx.1 hx.2).2.1.self_of_nhds
    simp only [neg_neg] at *
    rw [hqarg, hq', hm]
    simp_rw [hU, hV]
    constructor
    · have qd := And.intro (And.intro intValue?_two_complex ha) intValue?_two_complex
      have hdU : ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (U x) 2 :=
        hS.mono fun _ hx => ⟨intValue?_two_complex, Or.inl hx.1⟩
      have hdV : ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (V x) 2 :=
        hS.mono fun _ hx => ⟨intValue?_two_complex, Or.inl hx.2⟩
      exact And.intro
        (And.intro (And.intro (And.intro qd (And.intro qd.1 hdU)) (And.intro qd.1 hdV))
          (And.intro hF.1 (hA.mono fun _ hx => Or.inl ⟨hc0, Heads.sqrt_ne_zero_of_mem_slitPlane hx⟩)))
        (And.intro (And.intro (And.intro qd arcs) (And.intro intValue?_two_complex hbs)) (dom.mono fun _ hx => hx.1))
    · have hweight : d * r = -e := by
        apply mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero 2 hq0))
        calc
          (a * q ^ 2) * (d * r) = c * d := by rw [hcf]; ring
          _ = (a * q ^ 2) * -e := by
            rw [hq2]
            field_simp [ha]
            rw [hsw] at hrel
            simp only [neg_neg] at hrel
            linear_combination hrel.2
      have hfactor : d = -(a * e * q ^ 2 / c) := by
        rw [← neg_div]
        apply (eq_div_iff hc0).2
        rw [hcf]
        calc
          d * (a * q ^ 2 * r) = a * q ^ 2 * (d * r) := by ring
          _ = _ := by rw [hweight]; ring
      have dE := ((key t hA.self_of_nhds hS.self_of_nhds).2.2.2).const_mul d
      refine (dE.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      · change d * (V t / ComplexFunctions.sqrt (a * U t * V t)) =
          (d + e * t ^ 2) * (ComplexFunctions.sqrt (A t))⁻¹
        rw [← hfac, div_eq_mul_inv, ← mul_assoc]
        congr 1
        dsimp only [V]
        calc
          d * (1 - r * t ^ 2) = d - (d * r) * t ^ 2 := by ring
          _ = _ := by rw [hweight]; ring
      · change -(a * e * q * ComplexFunctions.sqrt (U x) * ComplexFunctions.sqrt (V x) *
            ((ComplexFunctions.sqrt (A x))⁻¹ * c⁻¹) * Heads.complexEllipticE (ComplexFunctions.arcsin (q * x)) (r / q ^ 2)) =
          d * (ComplexFunctions.sqrt (U x) * ComplexFunctions.sqrt (V x) /
            (q * ComplexFunctions.sqrt (a * U x * V x)) * Heads.complexEllipticE (ComplexFunctions.arcsin (q * x)) (r / q ^ 2))
        rw [← hfac, hfactor]
        simp only [div_eq_mul_inv, mul_inv]
        generalize ComplexFunctions.sqrt (A x) = w, ComplexFunctions.sqrt (U x) = u, ComplexFunctions.sqrt (V x) = v
        generalize Heads.complexEllipticE (ComplexFunctions.arcsin (q * x)) (r / q ^ 2) = ell
        field_simp [hq0, hc0]

/-- The positive leading-coefficient witness lies on the complex chart. -/
theorem rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnComplexArcsinChart_instance_complex :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "d" then 2 else
      if k = "b" then -3 else if k = "e" then -1 else 1
    let r := rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnComplexArcsinChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex ["x"]
      (Function.update env "x" 0) (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  have hs : ComplexFunctions.sqrt (2 : ℂ) ≠ 0 := by simp [complex_sqrt_eq_zero]
  norm_num [rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnComplexArcsinChart, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, undefinedOnBranchCutsOf, evalWithPowers,
    Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, FieldInterpretation.complex,
    PowerExtension.complex, quarticArctanCut, quarticArctanFactor, quarticArctanCoefficient,
    quarticArctanDiscriminant, Function.update, Complex.cpow_neg_one, Complex.cpow_two,
    intValue?_two_complex, intValue?_neg_one_complex, Complex.mem_slitPlane_iff, Complex.ext_iff,
    Complex.inv_re, Complex.inv_im, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, complex_sqrt_eq_zero, complex_sqrt_one, div_eq_mul_inv, hs]

end OSR.Rubi
