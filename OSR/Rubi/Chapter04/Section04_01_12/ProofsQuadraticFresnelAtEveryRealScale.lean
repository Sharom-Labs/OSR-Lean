module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules001To002
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter04.Section04_01_12.ProofsWithPrincipalValuesByRotation
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! The affine Fresnel scale has a constant-phase limit, and a real chart at negative curvature. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def zeroCurvature {𝕜 : Type} [Ring 𝕜] (s : String) : 𝕜 := if s = "d" then 0 else 1

local macro "sample_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| real_defined [$ts,*, zeroCurvature, Function.update, undefinedAtZerosOf,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, PowerExtension.real,
    intValue?_eq_some_iff, intValue_real_two, intValue_real_neg_one, Real.rpow_neg_one,
    Real.rpow_two] $[$l]?)

local macro "sample_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, zeroCurvature, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, Function.update, undefinedAtZerosOf, undefinedOnBranchCutsOf, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, Expr.variesWith, Expr.varList,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_neg_one] $[$l]?)

private theorem holds_constant_body_primitive {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {D : (String → 𝕜) → Expr → Prop} {C : (String → 𝕜) → Condition → Prop}
    {r : CalculusRule} (hr : r.shape = .antideriv)
    (hG : ∀ env t, D (Function.update env r.x t) r.body →
      D (Function.update env r.x t) r.result)
    (he : ∀ env, (∀ c ∈ r.conditions, C env c) → ∀ v t,
      evalWithPowers I P (Function.update env r.x v) r.body =
        evalWithPowers I P (Function.update env r.x t) r.body)
    (hR : ∀ env v, evalWithPowers I P (Function.update env r.x v) r.result =
      v * evalWithPowers I P (Function.update env r.x v) r.body) :
    r.HoldsOnDomain I P D C r.body := by
  simp only [CalculusRule.HoldsOnDomain, hr]
  intro env hc t hD
  refine ⟨hD.mono (hG env), ?_⟩
  have h : HasDerivAt (fun v : 𝕜 => v * evalWithPowers I P (Function.update env r.x t) r.body)
      (evalWithPowers I P (Function.update env r.x t) r.body) t := by
    simpa only [one_mul] using (hasDerivAt_id' t).mul_const
      (evalWithPowers I P (Function.update env r.x t) r.body)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
  exact (hR env v).trans (congrArg (v * ·) (he env hc v t))

/-- The printed rule has no restrictions on the affine coefficients. -/
def rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted : CalculusRule := { rubi04_01_12Rule001SinOfLinearSquaredClosedForm with
  id := "integration.rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted"
  conditions := [] }

noncomputable def rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_12Rule001SinOfLinearSquaredClosedForm.heads

/-- At `d = 0`, `e = f = 1`, and `x = 1`, the source is regular but the result divides by zero. -/
theorem rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted_not_holds_real :
    ¬ rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  apply not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted) rfl zeroCurvature 1 ?_ ?_ ?_ (h.2 E hE)
  · simp [rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted, rubi04_01_12Rule001SinOfLinearSquaredClosedForm]
  · filter_upwards [] with v
    sample_real [rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted, rubi04_01_12Rule001SinOfLinearSquaredClosedForm]
  · sample_real [rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted, rubi04_01_12Rule001SinOfLinearSquaredClosedForm, DefinedArgumentsWithPowers, evalArgumentsWithPowers]

/-- The same zero curvature makes the written complex primitive undefined. -/
theorem rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted_not_holds_complex :
    ¬ rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have bad := (((h.2 E hE).2.2 zeroCurvature ?_ (1 : ℂ) ?_).1.self_of_nhds)
  rotate_left
  · simp [rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted, rubi04_01_12Rule001SinOfLinearSquaredClosedForm]
  · filter_upwards [] with v
    sample_complex [rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted, rubi04_01_12Rule001SinOfLinearSquaredClosedForm]
  · sample_complex [rubi04_01_12Rule001SinOfLinearSquaredClosedFormAsPrinted, rubi04_01_12Rule001SinOfLinearSquaredClosedForm, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ComplexFunctions.sqrt] at bad

private theorem principal_root_guard (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hd : ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env (.ne (.var "d") (.int 0))) :
    ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex env (.ne (.app2 .root (.var "d") (.int 2)) (.int 0)) := by
  have hd' : env "d" ≠ 0 := by simpa [evalWithPowers] using hd.2.2
  refine ⟨by norm_num [HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, intValue?_eq_some_iff,
    PrincipalDomain.complex], trivial, ?_⟩
  simpa [evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, ComplexFunctions.sqrt]
    using (Complex.cpow_ne_zero_iff.2 (.inl hd') : (env "d") ^ (2⁻¹ : ℂ) ≠ 0)

/-- Nonzero complex curvature provides a nonzero principal square root without a sign or cut test. -/
theorem rubi04_01_12Rule001SinOfLinearSquaredClosedForm_holds_complex :
    rubi04_01_12Rule001SinOfLinearSquaredClosedForm.HoldsForAllExponentsWithHeads rubi04_01_12Rule001SinOfLinearSquaredClosedForm.heads .complex := by
  obtain ⟨heads, h⟩ := rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate_holds_complex
  refine ⟨heads, fun E hE => ?_⟩
  have proof := (h E hE).2.2
  refine ⟨by simp [rubi04_01_12Rule001SinOfLinearSquaredClosedForm], by simp [rubi04_01_12Rule001SinOfLinearSquaredClosedForm], ?_⟩
  intro env hc
  apply proof env
  intro c hm
  simp only [rubi04_01_12Rule001SinOfLinearSquaredClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact hc _ (by simp [rubi04_01_12Rule001SinOfLinearSquaredClosedForm])
  · exact hc _ (by simp [rubi04_01_12Rule001SinOfLinearSquaredClosedForm])
  · exact principal_root_guard E env (hc _ (by simp [rubi04_01_12Rule001SinOfLinearSquaredClosedForm]))

/-- A zero quadratic scale or slope makes the phase constant. -/
def rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase : CalculusRule := { rubi04_01_12Rule001SinOfLinearSquaredClosedForm with
  id := "integration.rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase"
  conditions := [.or (.eq (.var "d") (.int 0)) (.eq (.var "f") (.int 0))]
  result := .app2 .mul (.var "x") rubi04_01_12Rule001SinOfLinearSquaredClosedForm.body }

theorem rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase_holds_real : rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase.HoldsForAllExponents .real := by
  apply holds_constant_body_primitive (r := rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase, rubi04_01_12Rule001SinOfLinearSquaredClosedForm, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real] using hD
  · intro env hc v t
    have z := hc (.or (.eq (.var "d") (.int 0)) (.eq (.var "f") (.int 0))) (by simp [rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase])
    have hz : env "d" = 0 ∨ env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    rcases hz with hd | hf <;> simp [rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase, rubi04_01_12Rule001SinOfLinearSquaredClosedForm, evalWithPowers, Function.update, FieldInterpretation.real, *]
  · intro env t
    rfl

theorem rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase_holds_complex : rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase, rubi04_01_12Rule001SinOfLinearSquaredClosedForm, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex] using hD
  · intro env hc v t
    have z := hc (.or (.eq (.var "d") (.int 0)) (.eq (.var "f") (.int 0))) (by simp [rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase])
    have hz : env "d" = 0 ∨ env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    rcases hz with hd | hf <;> simp [rubi04_01_12Rule001SinOfLinearSquaredClosedFormConstantPhase, rubi04_01_12Rule001SinOfLinearSquaredClosedForm, evalWithPowers, Function.update, FieldInterpretation.complex, *]
  · intro env t
    rfl

/-- Use a real square root of the opposite curvature, with the parity of the trigonometric function. -/
def rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature : CalculusRule := { rubi04_01_12Rule001SinOfLinearSquaredClosedForm with
  id := "integration.rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature"
  conditions := [.gt (.int 0) (.var "d"), .ne (.var "f") (.int 0)]
  result := (.app1 .neg (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.var "f") (.app2 .root (.app1 .neg (.var "d")) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "FresnelS"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.pow (.const .pi) (.int (-1)))) (.int 2)) (.app2 .root (.app1 .neg (.var "d")) (.int 2))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))])))) }

noncomputable def rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature.heads : List HeadSemantics := rubi04_01_12Rule001SinOfLinearSquaredClosedForm.heads

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {GS : 𝕜 → 𝕜}

theorem rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (Q : SquareRootLaws I) (S : SignSymmetryLaws
    I) (hp : ∀ d, I.lt d 0 → I.lt 0 (-d)) (hS : FresnelSHeadHasItsMeaning I GS) (hh : I.rootDefined (I.pi * 2⁻¹) 2 ∧ I.rootDefined (2 * I.pi⁻¹) 2 ∧
      I.root (I.pi * 2⁻¹) 2 * I.root (2 * I.pi⁻¹) 2 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature.conditions rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature.body
        rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature.result := by
  intro env hcs t hF
  simp [rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature, rubi04_01_12Rule001SinOfLinearSquaredClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hS.head,
    hS.dom, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hd, hf⟩ := hcs
  obtain ⟨hr, hr0⟩ := Q.pos _ (hp _ hd)
  have hr2 := Q.sq _ hr
  obtain ⟨h1, h2, h3⟩ := hh
  have hpi := S.pi_ne
  refine ⟨⟨⟨h1, hr, .inl ⟨hf, hr0⟩⟩, ⟨.inl hpi, h2⟩, hr⟩, ?_⟩
  have hz : (I.root (2 * I.pi⁻¹) 2 * I.root (-d) 2 * (e + f * t)) ^ 2 =
      2 * I.pi⁻¹ * (-d) * (e + f * t) ^ 2 := by
    rw [mul_pow, mul_pow, Q.sq _ h2, hr2]
  refine (((hS.comp ((hasDerivAt_const_add_const_mul_id e f t).const_mul _)).const_mul _).neg).congr_deriv ?_
  rw [hz, show I.pi * 2⁻¹ * (2 * I.pi⁻¹ * (-d) * (e + f * t) ^ 2) = -(d * (e + f * t) ^ 2) by field_simp, S.sin_neg]
  generalize I.root (I.pi * 2⁻¹) 2 = r1 at *
  generalize I.root (2 * I.pi⁻¹) 2 = r2 at *
  field_simp
  linear_combination I.sin (d * (e + f * t) ^ 2) * h3

end

theorem rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature.heads
    rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature.heads, rubi04_01_12Rule001SinOfLinearSquaredClosedForm.heads, Heads.fresnelS],
    fun E hE => rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (SquareRootLaws.real E) (SignSymmetryLaws.real
        E) (fun _ hd => neg_pos.mpr hd)
      (FresnelSHeadHasItsMeaning.real (by simp [rubi04_01_12Rule001SinOfLinearSquaredClosedFormNegativeCurvature.heads, rubi04_01_12Rule001SinOfLinearSquaredClosedForm.heads]) hE)
      (root_half_pi_mul_root_two_div_pi_real E)⟩

/-- The printed rule has no restrictions on the affine coefficients. -/
def rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted : CalculusRule := { rubi04_01_12Rule002CosOfLinearSquaredClosedForm with
  id := "integration.rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted"
  conditions := [] }

noncomputable def rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted.heads : List HeadSemantics := rubi04_01_12Rule002CosOfLinearSquaredClosedForm.heads

/-- At `d = 0`, `e = f = 1`, and `x = 1`, the source is regular but the result divides by zero. -/
theorem rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted_not_holds_real :
    ¬ rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  apply not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted) rfl zeroCurvature 1 ?_ ?_ ?_ (h.2 E hE)
  · simp [rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted, rubi04_01_12Rule002CosOfLinearSquaredClosedForm]
  · filter_upwards [] with v
    sample_real [rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted, rubi04_01_12Rule002CosOfLinearSquaredClosedForm]
  · sample_real [rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted, rubi04_01_12Rule002CosOfLinearSquaredClosedForm, DefinedArgumentsWithPowers, evalArgumentsWithPowers]

/-- The same zero curvature makes the written complex primitive undefined. -/
theorem rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted_not_holds_complex :
    ¬ rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have bad := (((h.2 E hE).2.2 zeroCurvature ?_ (1 : ℂ) ?_).1.self_of_nhds)
  rotate_left
  · simp [rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted, rubi04_01_12Rule002CosOfLinearSquaredClosedForm]
  · filter_upwards [] with v
    sample_complex [rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted, rubi04_01_12Rule002CosOfLinearSquaredClosedForm]
  · sample_complex [rubi04_01_12Rule002CosOfLinearSquaredClosedFormAsPrinted, rubi04_01_12Rule002CosOfLinearSquaredClosedForm, DefinedArgumentsWithPowers, evalArgumentsWithPowers, ComplexFunctions.sqrt] at bad

/-- Nonzero complex curvature provides a nonzero principal square root without a sign or cut test. -/
theorem rubi04_01_12Rule002CosOfLinearSquaredClosedForm_holds_complex :
    rubi04_01_12Rule002CosOfLinearSquaredClosedForm.HoldsForAllExponentsWithHeads rubi04_01_12Rule002CosOfLinearSquaredClosedForm.heads .complex := by
  obtain ⟨heads, h⟩ := rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate_holds_complex
  refine ⟨heads, fun E hE => ?_⟩
  have proof := (h E hE).2.2
  refine ⟨by simp [rubi04_01_12Rule002CosOfLinearSquaredClosedForm], by simp [rubi04_01_12Rule002CosOfLinearSquaredClosedForm], ?_⟩
  intro env hc
  apply proof env
  intro c hm
  simp only [rubi04_01_12Rule002CosOfLinearSquaredClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact hc _ (by simp [rubi04_01_12Rule002CosOfLinearSquaredClosedForm])
  · exact hc _ (by simp [rubi04_01_12Rule002CosOfLinearSquaredClosedForm])
  · exact principal_root_guard E env (hc _ (by simp [rubi04_01_12Rule002CosOfLinearSquaredClosedForm]))

/-- A zero quadratic scale or slope makes the phase constant. -/
def rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase : CalculusRule := { rubi04_01_12Rule002CosOfLinearSquaredClosedForm with
  id := "integration.rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase"
  conditions := [.or (.eq (.var "d") (.int 0)) (.eq (.var "f") (.int 0))]
  result := .app2 .mul (.var "x") rubi04_01_12Rule002CosOfLinearSquaredClosedForm.body }

theorem rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase_holds_real : rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase.HoldsForAllExponents .real := by
  apply holds_constant_body_primitive (r := rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase, rubi04_01_12Rule002CosOfLinearSquaredClosedForm, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real] using hD
  · intro env hc v t
    have z := hc (.or (.eq (.var "d") (.int 0)) (.eq (.var "f") (.int 0))) (by simp [rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase])
    have hz : env "d" = 0 ∨ env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    rcases hz with hd | hf <;> simp [rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase, rubi04_01_12Rule002CosOfLinearSquaredClosedForm, evalWithPowers, Function.update, FieldInterpretation.real, *]
  · intro env t
    rfl

theorem rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase_holds_complex : rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase.HoldsForAllExponents .complex := by
  apply holds_constant_body_primitive (r := rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase) rfl
  · intro env t hD
    simpa [rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase, rubi04_01_12Rule002CosOfLinearSquaredClosedForm, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, HasValueOffCuts, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.complex] using hD
  · intro env hc v t
    have z := hc (.or (.eq (.var "d") (.int 0)) (.eq (.var "f") (.int 0))) (by simp [rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase])
    have hz : env "d" = 0 ∨ env "f" = 0 := by
      simpa [ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers] using z
    rcases hz with hd | hf <;> simp [rubi04_01_12Rule002CosOfLinearSquaredClosedFormConstantPhase, rubi04_01_12Rule002CosOfLinearSquaredClosedForm, evalWithPowers, Function.update, FieldInterpretation.complex, *]
  · intro env t
    rfl

/-- Use a real square root of the opposite curvature, with the parity of the trigonometric function. -/
def rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature : CalculusRule := { rubi04_01_12Rule002CosOfLinearSquaredClosedForm with
  id := "integration.rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature"
  conditions := [.gt (.int 0) (.var "d"), .ne (.var "f") (.int 0)]
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.const .pi) (.pow (.int 2) (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.var "f") (.app2 .root (.app1 .neg (.var "d")) (.int 2))) (.int (-1)))) (.head ⟨"rubi1", "FresnelC"⟩ (.args [(.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.int 2) (.pow (.const .pi) (.int (-1)))) (.int 2)) (.app2 .root (.app1 .neg (.var "d")) (.int 2))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]))) }

noncomputable def rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature.heads : List HeadSemantics := rubi04_01_12Rule002CosOfLinearSquaredClosedForm.heads

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {GC : 𝕜 → 𝕜}

theorem rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (Q : SquareRootLaws I) (S : SignSymmetryLaws
    I) (hp : ∀ d, I.lt d 0 → I.lt 0 (-d)) (hC : FresnelCHeadHasItsMeaning I GC) (hh : I.rootDefined (I.pi * 2⁻¹) 2 ∧ I.rootDefined (2 * I.pi⁻¹) 2 ∧
      I.root (I.pi * 2⁻¹) 2 * I.root (2 * I.pi⁻¹) 2 = 1) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature.conditions rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature.body
        rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature.result := by
  intro env hcs t hF
  simp [rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature, rubi04_01_12Rule002CosOfLinearSquaredClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hC.head,
    hC.dom, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hd, hf⟩ := hcs
  obtain ⟨hr, hr0⟩ := Q.pos _ (hp _ hd)
  have hr2 := Q.sq _ hr
  obtain ⟨h1, h2, h3⟩ := hh
  have hpi := S.pi_ne
  refine ⟨⟨⟨h1, hr, .inl ⟨hf, hr0⟩⟩, ⟨.inl hpi, h2⟩, hr⟩, ?_⟩
  have hz : (I.root (2 * I.pi⁻¹) 2 * I.root (-d) 2 * (e + f * t)) ^ 2 =
      2 * I.pi⁻¹ * (-d) * (e + f * t) ^ 2 := by
    rw [mul_pow, mul_pow, Q.sq _ h2, hr2]
  refine ((hC.comp ((hasDerivAt_const_add_const_mul_id e f t).const_mul _)).const_mul _).congr_deriv ?_
  rw [hz, show I.pi * 2⁻¹ * (2 * I.pi⁻¹ * (-d) * (e + f * t) ^ 2) = -(d * (e + f * t) ^ 2) by field_simp, S.cos_neg]
  generalize I.root (I.pi * 2⁻¹) 2 = r1 at *
  generalize I.root (2 * I.pi⁻¹) 2 = r2 at *
  field_simp
  linear_combination I.cos (d * (e + f * t) ^ 2) * h3

end

theorem rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature.heads
    rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature.heads, rubi04_01_12Rule002CosOfLinearSquaredClosedForm.heads, Heads.fresnelC],
    fun E hE => rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (SquareRootLaws.real E) (SignSymmetryLaws.real
        E) (fun _ hd => neg_pos.mpr hd)
      (FresnelCHeadHasItsMeaning.real (by simp [rubi04_01_12Rule002CosOfLinearSquaredClosedFormNegativeCurvature.heads, rubi04_01_12Rule002CosOfLinearSquaredClosedForm.heads]) hE)
      (root_half_pi_mul_root_two_div_pi_real E)⟩

end OSR.Rubi
