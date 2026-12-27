module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_03.Lemmas
public import OSR.Rubi.Chapter08.Section08_03.LemmasExpIntegralERecurrence
public import OSR.Rubi.Chapter08.Section08_03.StatedRules001To027
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmSubstitution
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.3: `ExpIntegralEi (d (a + b ln(c x ^ n))) / x` (core v2 layout, docs/core-v2.md)

RUBI's result has no integral: it is `1/n ExpIntegralEi (d (a + b ln(c x ^ n)))`, whose derivative is another
function.  With the integral, `1/n (∫ ExpIntegralEi (d (a + b y)) dy)[y = ln(c x ^ n)]`, the formula holds. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `ExpIntegralEi (d (a + b y))`. -/
abbrev Section08_03.expIntegralEiOfLinear (y : Expr) : Expr :=
  .head ⟨"rubi1", "ExpIntegralEi"⟩
    (.args [(.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") y)))])

/-- `rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedForm` with the integral that RUBI's result leaves out. -/
def rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedFormCorrected : CalculusRule := {rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedForm with
  id := rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedForm.id ++ "Corrected"
  shape := .antiderivSubst
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", Section08_03.expIntegralEiOfLinear (.var "x"))]
  substs := [("I1", (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))]
  conditions := [.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)]
  offCutComplex := [(.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))]}

noncomputable def rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedFormCorrected.heads : List HeadSemantics := [OSR.Heads.expIntegralEi]

theorem rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedFormCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedFormCorrected.heads rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedFormCorrected .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_log_substitution_real (H' := Section08_03.expIntegralEiOfLinear (.app1 .ln cTimesXToTheN)) (H := Section08_03.expIntegralEiOfLinear (.var "x")) rfl
    (by simp [AllHeadsHaveMeaning, rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedFormCorrected.heads, Heads.expIntegralEi]) (by simp [rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedFormCorrected])
    fun E env v => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers]

theorem rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedFormCorrected_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedFormCorrected.heads rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedFormCorrected .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_ln_complex (H' := Section08_03.expIntegralEiOfLinear (.app1 .ln cTimesXToTheN)) (H := Section08_03.expIntegralEiOfLinear (.var "x")) rfl (by decide)
    (by simp [AllHeadsHaveMeaning, rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedFormCorrected.heads, Heads.expIntegralEi]) (by simp [rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedFormCorrected])
    (by simp [rubi08_03Rule022ExpIntegralEiOfLinearInLogOfXPowerOverXClosedFormCorrected]) (by decide) (by decide)
    fun E env v => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers]

/-! ### `ExpIntegralEi[b x] / x`

`ExpIntegralEi[b x] + ExpIntegralE[1, -b x]` is locally constant: it is `0` over ℝ, where `b x < 0`, and
`π i` or `-π i` over ℂ. -/

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {Ei : 𝕜 → 𝕜} {E1 : 𝕜 → 𝕜 → 𝕜}
  {D : Set 𝕜} {D1 : 𝕜 → Set 𝕜}

theorem Section08_03.hasDerivAt_expIntegralEi_add_expIntegralE_one_eq_zero (ei : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp D)
    (ec : ExponentialIntegralEDerivativeLaws I E1 D1) (es : ExponentialIntegralERecurrenceLaws I E1 D1) {b t : 𝕜} (h1 : b * t ∈ D)
    (h2 : ∀ s, -(b * t) ∈ D1 s) : HasDerivAt (fun v => Ei (b * v) + E1 1 (-(b * v))) 0 t := by
  obtain ⟨g, hg, hg'⟩ := ei.deriv _ h1
  have h0 : b * t ≠ 0 := neg_ne_zero.1 (ec.ne_zero _ _ (h2 1))
  have h3 := es.step _ (h2) 0
  rw [neg_neg, zero_mul, sub_zero] at h3
  have hb : HasDerivAt (fun v => b * v) b t := by simpa using (hasDerivAt_id' t).const_mul b
  refine ((hg.comp t hb).fun_add ((ec.deriv 1 _ (h2 1)).comp t hb.fun_neg)).congr_deriv ?_
  rw [add_neg_cancel]
  have h4 : g = -E1 0 (-(b * t)) := mul_right_cancel₀ h0 (by linear_combination hg' - h3)
  rw [h4]
  ring

/-- The formula with a function `l` that has the derivative `1 / x`. -/
theorem Section08_03.hasDerivAt_antiderivative_of_expIntegralEi_div (ei : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ Ei I.exp D)
    (ec : ExponentialIntegralEDerivativeLaws I E1 D1) (es : ExponentialIntegralERecurrenceLaws I E1 D1) {l Φ : 𝕜 → 𝕜} {b t : 𝕜}
    (h1 : b * t ∈ D) (h2 : ∀ s, -(b * t) ∈ D1 s) (hl : HasDerivAt l t⁻¹ t)
    (hΦ : HasDerivAt Φ (E1 1 (-(b * t)) * t⁻¹) t) :
    HasDerivAt (fun v => l v * (Ei (b * v) + E1 1 (-(b * v))) + -Φ v) (Ei (b * t) * t⁻¹) t :=
  ((hl.fun_mul (hasDerivAt_expIntegralEi_add_expIntegralE_one_eq_zero ei ec es h1 h2)).fun_add hΦ.fun_neg).congr_deriv (by ring)
end

/-- RUBI 8.3 #11, over ℂ off the cuts of `ln(x)` and `ExpIntegralE[1, -b x]`. -/
theorem rubi08_03Rule011ExpIntegralEiOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule011ExpIntegralEiOverXReduction.heads rubi08_03Rule011ExpIntegralEiOverXReduction .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule011ExpIntegralEiOverXReduction.heads, Heads.expIntegralEi, Heads.expIntegralE], fun E hE =>
    ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_,
    reductionHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane fun env hcs t hF => ?_⟩⟩
  · have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi08_03Rule011ExpIntegralEiOverXReduction])
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨.of_forall fun _ => trivial, (HasNonzeroDerivativeNear.var t).congr fun v => by simp [evalWithPowers]⟩
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨.of_forall fun _ => by simp [DefinedWithPowers],
        ((HasNonzeroDerivativeNear.var t).const_mul (neg_ne_zero.2 hb)).congr fun v => by simp [evalWithPowers]⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  have ei := Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex (E := E) (hE.of_single_head (by simp [rubi08_03Rule011ExpIntegralEiOverXReduction.heads]))
  have ec := Section08_03.ExponentialIntegralEDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_03Rule011ExpIntegralEiOverXReduction.heads]))
  simp [rubi08_03Rule011ExpIntegralEiOverXReduction, CalculusRule.awayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ei.head, ei.dom, ec.head,
    ec.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b at *
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, b * x ∈ Complex.slitPlane := ‹_›
  have hx : ∀ᶠ x in 𝓝 t, x ∈ Complex.slitPlane := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, -(b * x) ∈ Complex.slitPlane := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, -(b * x) ∈ Heads.expIntegralEDomain 1 := hn.mono fun x h => .inl h
  have h2 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ (PowerExtension.complexWithHeads E).powDefined x (-1) :=
    hx.mono fun x h => .inl (Complex.slitPlane_ne_zero h)
  have h3 : ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).lnDefined x :=
    hx.mono fun x h => Complex.slitPlane_ne_zero h
  refine ⟨by from_hyps, fun Φ H => ⟨by from_hyps, ?_⟩⟩
  exact Section08_03.hasDerivAt_antiderivative_of_expIntegralEi_div ei ec (Section08_03.ExponentialIntegralERecurrenceLaws.complex E) hD.self_of_nhds
    (fun s => .inl hn.self_of_nhds) (Complex.hasDerivAt_log hx.self_of_nhds) H

/-- `rubi08_03Rule011ExpIntegralEiOverXReduction` for ℝ, with `ln |x|` instead of `ln(x)`.  `ExpIntegralE[1, -b x]` has a value for `b x < 0`
only. -/
def rubi08_03Rule011ExpIntegralEiOverXReductionCorrected : CalculusRule := {rubi08_03Rule011ExpIntegralEiOverXReduction with
  id := rubi08_03Rule011ExpIntegralEiOverXReduction.id ++ "Corrected"
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app1 .abs (.var "x"))) (.app2 .add (.head ⟨"rubi1", "ExpIntegralEi"⟩ (.args [(.app2 .mul (.var "b") (.var "x"))])) (.head ⟨"rubi1", "ExpIntegralE"⟩ (.args [(.int 1), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))])))) (.app2 .mul (.int (-1)) (.var "I1")))
  offCutReal := [(.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]
  offCutComplex := []}

noncomputable def rubi08_03Rule011ExpIntegralEiOverXReductionCorrected.heads : List HeadSemantics :=
  [OSR.Heads.expIntegralEi, OSR.Heads.expIntegralE]

theorem rubi08_03Rule011ExpIntegralEiOverXReductionCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule011ExpIntegralEiOverXReductionCorrected.heads rubi08_03Rule011ExpIntegralEiOverXReductionCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule011ExpIntegralEiOverXReductionCorrected.heads, Heads.expIntegralEi, Heads.expIntegralE],
    fun E hE => ⟨fun env hcs _ => ?_, reductionHoldsForAllExponents_undefinedOnBranchCutsOf pow_half_defined_iff_pos_real fun env hcs t hF => ?_⟩⟩ <;>
  have K := PowerDerivativeLaws.realWithHeads E <;>
  have ei := Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real (E := E) (hE.of_single_head (by simp [rubi08_03Rule011ExpIntegralEiOverXReductionCorrected.heads])) <;>
  have ec := Section08_03.ExponentialIntegralEDerivativeLaws.real (E := E) (hE.of_single_head (by simp [rubi08_03Rule011ExpIntegralEiOverXReductionCorrected.heads]))
  · have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi08_03Rule011ExpIntegralEiOverXReductionCorrected, rubi08_03Rule011ExpIntegralEiOverXReduction])
    have h : ∀ᶠ v in 𝓝 (-(env "b")⁻¹), 0 < -(env "b" * v) :=
      ((continuous_const.mul continuous_id).neg.tendsto _).eventually (lt_mem_nhds (by simp [hb]))
    refine ⟨_, h.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ?_⟩
    have h1 : env "b" * v ≠ 0 := (neg_pos.1 hv).ne
    have h2 := right_ne_zero_of_mul h1
    simp [rubi08_03Rule011ExpIntegralEiOverXReductionCorrected, rubi08_03Rule011ExpIntegralEiOverXReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ei.dom, h2, hb, neg_pos.1 hv]
  simp [rubi08_03Rule011ExpIntegralEiOverXReductionCorrected, rubi08_03Rule011ExpIntegralEiOverXReduction, CalculusRule.awayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ei.head,
    ei.dom, ec.head, ec.dom, K.pow_neg_one, ln_abs_real, abs_defined_real, ln_defined_abs_real] at hcs hF ⊢
  generalize env "b" = b at *
  casesm* _ ∧ _
  have hx : ∀ᶠ x in 𝓝 t, ¬x = 0 := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, b * x < 0 := ‹_›
  have h1 : ∀ᶠ x in 𝓝 t, -(b * x) ∈ Heads.realExpIntegralEDomain 1 :=
    hn.mono fun x h => .inl (neg_pos.2 h)
  have h2 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ (PowerExtension.realWithHeads E).powDefined x (-1) := hx.mono fun x h => .inl h
  refine ⟨by from_hyps, fun Φ H => ⟨by from_hyps, ?_⟩⟩
  exact Section08_03.hasDerivAt_antiderivative_of_expIntegralEi_div ei ec (Section08_03.ExponentialIntegralERecurrenceLaws.real E) hn.self_of_nhds.ne
    (fun s => .inl (neg_pos.2 hn.self_of_nhds)) (Real.hasDerivAt_log hx.self_of_nhds) H

end

end OSR.Rubi
