module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules014To025
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.EvenSlopeIntegralAbs
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.HalfAngleIntegralFunctions
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.VariableExcludedPoints

@[expose] public section

/-! A regular inverse-sine source can give a negative real cosine-integral argument. -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def negativeCiSample (v : String) : ℝ := if v = "a" ∨ v = "d" then -1 else 1

private theorem negative_shifted_arcsin_source : ∀ᶠ v : ℝ in 𝓝 1,
    (-1 ≤ 1 - v ^ 2 ∧ 1 - v ^ 2 ≤ 1) ∧ -1 + Real.arcsin (1 - v ^ 2) ≠ 0 := by
  have f : Continuous (fun v : ℝ => 1 - v ^ 2) := by fun_prop
  have g : Continuous (fun v : ℝ => -1 + Real.arcsin (1 - v ^ 2)) := by fun_prop
  filter_upwards [f.continuousAt.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 1 - 1 ^ 2)),
    f.continuousAt.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) - 1 ^ 2 < 1)),
    g.continuousAt.eventually_ne (show -1 + Real.arcsin (1 - (1 : ℝ) ^ 2) ≠ 0 by norm_num)] with v hl hu hn
  exact ⟨⟨hl.le, hu.le⟩, hn⟩

local macro "neg_ci_values" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, negativeCiSample, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Function.update,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.real,
    PowerExtension.realWithHeads, intValue?_eq_some_iff, intValue_real_neg_one, Real.rpow_natCast,
    Real.rpow_neg_one, sub_eq_add_neg])

/-- The printed selector is just `c² = 1`. -/
def rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted : CalculusRule :=
  { rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm with
    id := rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.id ++ "AsPrinted"
    conditions := rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.conditions.take 1
    excluded := [] }

noncomputable def rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics := rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads

/-- With `a=d=-1, b=c=1` at `x=1`, the source has a value but the written real `Ci` reads `-1/2`. -/
theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted_not_holds_real : ¬ rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have ci := Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads]))
  have hD := h.2 E hE
  change rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.HoldsOnDomain _ _ _ _ rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.body at hD
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted) rfl negativeCiSample 1 ?_ ?_ ?_ hD
  · intro c hc
    have he : c = rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.conditions[0] := by simpa [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm] using hc
    subst c
    neg_ci_values [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm]
  · filter_upwards [negative_shifted_arcsin_source] with v ⟨⟨hl, hu⟩, hn⟩
    neg_ci_values [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm]
    exact ⟨⟨by linarith, by linarith⟩, .inl (by simpa [sub_eq_add_neg] using hn)⟩
  · have hci : ¬ E.headDefined ⟨"rubi1", "CosIntegral"⟩ [-(1 / 2)] := by
      intro hd
      have := (ci.dom (-(1 / 2))).1 hd
      norm_num at this
    neg_ci_values [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm, hci]

/-- The printed selector is just `c² = 1`. -/
def rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted : CalculusRule :=
  { rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm with
    id := rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.id ++ "AsPrinted"
    conditions := rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.conditions.take 1
    excluded := [] }

noncomputable def rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads : List HeadSemantics := rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads

/-- With `a=d=-1, b=c=1` at `x=1`, the source has a value but the written real `Ci` reads `-1/2`. -/
theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted_not_holds_real : ¬ rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have ci := Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]))
  have hD := h.2 E hE
  change rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.HoldsOnDomain _ _ _ _ rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.body at hD
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted) rfl negativeCiSample 1 ?_ ?_ ?_ hD
  · intro c hc
    have he : c = rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.conditions[0] := by simpa [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm] using hc
    subst c
    neg_ci_values [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm]
  · filter_upwards [negative_shifted_arcsin_source] with v ⟨⟨hl, hu⟩, hn⟩
    neg_ci_values [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm]
    exact ⟨⟨by linarith, by linarith⟩, .inl (by simpa [sub_eq_add_neg] using hn)⟩
  · have hci : ¬ E.headDefined ⟨"rubi1", "CosIntegral"⟩ [-(1 / 2)] := by
      intro hd
      have := (ci.dom (-(1 / 2))).1 hd
      norm_num at this
    neg_ci_values [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm, hci]


section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Ci Si : 𝕜 → 𝕜} {DC DS : Set 𝕜}

/-- Evaluate the cosine integral at the absolute shifted angle, leaving the source unchanged. -/
def rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument : CalculusRule :=
  { rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm with
    id := rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.id ++ "WithAbsoluteCosIntegralArgument"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app1 .abs (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .mul (.var "c") (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))))]))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1))))) }

noncomputable def rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.heads : List HeadSemantics := rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads
private theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hcut : ∀ u : 𝕜, u ≠ 0 → u ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.conditions
      (undefinedAtZerosOf rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.body [.var "x"])
      rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two, intValue_real_two, intValue_real_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [mul_comm (c * (b⁻¹ * 2⁻¹))]
  obtain ⟨hc, hb0, _, hd⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id
      (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) * (c * (b⁻¹ * 2⁻¹)) ∈ DC := by
    have hc0 : c ≠ 0 := by intro hz; simp [hz] at hc
    filter_upwards [hu] with v hz
    exact hcut _ (mul_ne_zero hz (mul_ne_zero hc0 (mul_ne_zero (inv_ne_zero hb0) (inv_ne_zero h02))))
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD] with v h1 h2 h3 h4
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := c) si ci hDS hb0 hc (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds hD.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_inv (g := d⁻¹ * (b⁻¹ * 2⁻¹)) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := d⁻¹ * (b⁻¹ * 2⁻¹)) e2 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  linear_combination -(b⁻¹ * 2⁻¹ * ((c * I.cos (a * (b⁻¹ * 2⁻¹)) - I.sin (a * (b⁻¹ * 2⁻¹))) * Ci ((a
      + b * θ v) * (c * (b⁻¹ * 2⁻¹))) +
    (c * I.cos (a * (b⁻¹ * 2⁻¹)) + I.sin (a * (b⁻¹ * 2⁻¹))) * Si ((a + b * θ v) * (c * (b⁻¹ *
        2⁻¹))))) * h7 +
    ((I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹ * d⁻¹ * b⁻¹ * 2⁻¹ * I.cos (a * (b⁻¹ *
        2⁻¹)) *
      (Ci ((a + b * θ v) * (c * (b⁻¹ * 2⁻¹))) + Si ((a + b * θ v) * (c * (b⁻¹ * 2⁻¹))))) * hc

/-- On both nonzero shifted-angle charts, evenness of cosine preserves the derivative. -/
theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument_holds_real :
    rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.HoldsForAllExponentsWithHeads rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.heads .real := by
  refine ⟨by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.sinIntegral, Heads.cosIntegral], fun E hE => ?_⟩
  refine ⟨excludedPointsAreIsolated_var, ?_⟩
  let A := absArgumentsOf E ⟨"rubi1", "CosIntegral"⟩
  have si := (Section08_04.sinIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads]))).of_abs_arguments_other
    (target := ⟨"rubi1", "CosIntegral"⟩) (by decide)
  have ci := (Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads]))).of_abs_arguments Real.cos_neg
  have H := rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument_holds_of_laws (I := FieldInterpretation.real.withHeadInterpretation A)
    (PowerDerivativeLaws.realWithHeads A) (HalfPowerDerivativeLaws.real A) si ci (fun _ => trivial) (fun _ h => h)
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 ?_
  intro env hc t hF
  have hx := antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.1 H env
    (by simpa [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      A, absArgumentsOf, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] using hc) t
    (by simpa [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm, ExcludedExpressionsNonzeroNear, DefinedWithPowers, evalWithPowers,
      A, absArgumentsOf, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] using hF)
  simpa [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    A, absArgumentsOf, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    FieldInterpretation.real, OpenMathSymbol.mk.injEq] using hx

/-- Evaluate the cosine integral at the absolute shifted angle, leaving the source unchanged. -/
def rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument : CalculusRule :=
  { rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm with
    id := rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.id ++ "WithAbsoluteCosIntegralArgument"
    result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d")) (.pow (.var "x") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2))) (.pow (.var "x") (.int 4)))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.var "x")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.var "c") (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "CosIntegral"⟩ (.args [(.app1 .abs (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))))))))]))) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.app2 .add (.app1 .cos (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.var "a") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))))))) (.head ⟨"rubi1", "SinIntegral"⟩ (.args [(.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))))]))) (.pow (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 2))) (.app2 .add (.app1 .cos (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app1 .sin (.app2 .mul (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.pow (.int 2) (.int (-1)))))))) (.int (-1))))) }

noncomputable def rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.heads : List HeadSemantics := rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads
private theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hcut : ∀ u : 𝕜, u ≠ 0 → u ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.conditions
      (undefinedAtZerosOf rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.body [.var "x"])
      rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [mul_comm (c * (b⁻¹ * 2⁻¹))]
  have h04 : (4 : 𝕜) ≠ 0 := by
    rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h02 h02
  obtain ⟨hc, hb0, _, hd⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨⟨ha, hi⟩, hv⟩ := hF
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.root_eq_half_arcsin (r := -(2 * c * d * v ^ 2) + -(d ^ 2 * v ^ 4)) hc h (by linear_combination hc)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) * (c * (b⁻¹ * 2⁻¹)) ∈ DC := by
    have hc0 : c ≠ 0 := by intro hz; simp [hz] at hc
    filter_upwards [hu] with v hz
    exact hcut _ (mul_ne_zero hz (mul_ne_zero hc0 (mul_ne_zero (inv_ne_zero hb0) (inv_ne_zero h02))))
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, h04]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := c) si ci hDS hb0 hc (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds hD.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_inv_sq (g := c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹)) (h := -(d⁻¹ * (b⁻¹ * 2⁻¹)))
      hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹)) e1 (by
      rfl))
    (by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  linear_combination -((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2 - ((b ^ 2)⁻¹ * 4⁻¹ *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹))) * Ci ((a + b * θ v) * (c * (b⁻¹ *
        2⁻¹))) - (I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * Si ((a + b * θ v) * (c *
        (b⁻¹ * 2⁻¹))))) * h7

/-- On both nonzero shifted-angle charts, evenness of cosine preserves the derivative. -/
theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument_holds_real :
    rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.HoldsForAllExponentsWithHeads rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.heads .real := by
  refine ⟨by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, AllHeadsHaveMeaning, Heads.sinIntegral, Heads.cosIntegral], fun E hE => ?_⟩
  refine ⟨excludedPointsAreIsolated_var, ?_⟩
  let A := absArgumentsOf E ⟨"rubi1", "CosIntegral"⟩
  have si := (Section08_04.sinIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]))).of_abs_arguments_other
    (target := ⟨"rubi1", "CosIntegral"⟩) (by decide)
  have ci := (Section08_04.cosIntegral_derivativeLaws_real (hE.of_single_head (by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads]))).of_abs_arguments Real.cos_neg
  have H := rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument_holds_of_laws (I := FieldInterpretation.real.withHeadInterpretation A)
    (PowerDerivativeLaws.realWithHeads A) (HalfPowerDerivativeLaws.real A) si ci (fun _ => trivial) (fun _ h => h)
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 ?_
  intro env hc t hF
  have hx := antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.1 H env
    (by simpa [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      A, absArgumentsOf, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] using hc) t
    (by simpa [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm, ExcludedExpressionsNonzeroNear, DefinedWithPowers, evalWithPowers,
      A, absArgumentsOf, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] using hF)
  simpa [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormWithAbsoluteCosIntegralArgument, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    A, absArgumentsOf, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    FieldInterpretation.real, OpenMathSymbol.mk.injEq] using hx

end

/-- With `b = 0` or `d = 0`, the source value is constant in `x`. -/
def rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle : CalculusRule :=
  { rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted with
    id := rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.id ++ "AtConstantAngle"
    conditions := rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.conditions ++ [.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))]
    result := .app2 .mul (.var "x") rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.body }

theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle_holds_real : rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.HoldsForAllExponents .real := by
  change rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hz := hc (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm])
    have hz' : env "b" = 0 ∨ env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.real] using hz
    rcases hz' with hb | hd <;>
      simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm, evalWithPowers,
        FieldInterpretation.real, Function.update, *]
  · intro env v
    simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm, evalWithPowers, Function.update]

theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle_holds_complex : rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.HoldsForAllExponents .complex := by
  change rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex (HasValueOffCuts _ _ PrincipalDomain.complex rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.varyingVariables) (ConditionHoldsWithPrincipalValues _ _ PrincipalDomain.complex) rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hz := hc (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm])
    have hz' : env "b" = 0 ∨ env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.complex, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList] using hz
    rcases hz' with hb | hd <;>
      simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm, evalWithPowers,
        FieldInterpretation.complex, Function.update, *]
  · intro env v
    simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm, evalWithPowers, Function.update]

/-- With `b = 0` or `d = 0`, the source value is constant in `x`. -/
def rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle : CalculusRule :=
  { rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted with
    id := rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.id ++ "AtConstantAngle"
    conditions := rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted.conditions ++ [.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))]
    result := .app2 .mul (.var "x") rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.body }

theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle_holds_real : rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.HoldsForAllExponents .real := by
  change rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.HoldsOnDomain FieldInterpretation.real PowerExtension.real (DefinedWithPowers _ _) (ConditionHoldsWithPowers _ _) rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hz := hc (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm])
    have hz' : env "b" = 0 ∨ env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.real] using hz
    rcases hz' with hb | hd <;>
      simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm, evalWithPowers,
        FieldInterpretation.real, Function.update, *]
  · intro env v
    simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm, evalWithPowers, Function.update]

theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle_holds_complex : rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.HoldsForAllExponents .complex := by
  change rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex (HasValueOffCuts _ _ PrincipalDomain.complex rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.varyingVariables) (ConditionHoldsWithPrincipalValues _ _ PrincipalDomain.complex) rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle.body
  apply holds_constant_body_primitive rfl
  · intro env t hD
    exact ⟨trivial, hD⟩
  · intro env hc v t
    have hz := hc (.or (.eq (.var "b") (.int 0)) (.eq (.var "d") (.int 0))) (by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm])
    have hz' : env "b" = 0 ∨ env "d" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
        FieldInterpretation.complex, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList] using hz
    rcases hz' with hb | hd <;>
      simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm, evalWithPowers,
        FieldInterpretation.complex, Function.update, *]
  · intro env v
    simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAtConstantAngle, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAsPrinted, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm, evalWithPowers, Function.update]

end OSR.Rubi
