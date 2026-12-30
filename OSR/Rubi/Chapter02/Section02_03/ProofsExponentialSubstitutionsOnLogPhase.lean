module

public import OSR.Rubi.Chapter02.Section02_03.ProofsExponentialGaussOnFullComplexSource
public import OSR.Rubi.Chapter02.Section02_03.StatedRules022To106AndUnreleasedRule107AndVersion4_16Rules004To030
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Written exponential substitutions on a principal branch -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local macro "read_ratio_cut" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, Function.update, intValue?_eq_some_iff, Complex.cpow_neg_one,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.args])

private theorem log_neg_one_ne_zero : Complex.log (-1 : ℂ) ≠ 0 := by
  intro hz
  have he := Complex.exp_log (show (-1 : ℂ) ≠ 0 by norm_num)
  rw [hz, Complex.exp_zero] at he
  norm_num at he

private def releaseCutSample (slope k : String) : ℂ :=
  if k = slope then (Real.sqrt 2 : ℂ) else if k = "F" ∨ k = "G" then -1
  else if k = "a" then 2 else if k = "c" ∨ k = "f" then 0 else 1

private theorem sqrt_two_real_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private theorem sqrt_two_not_int_cast (k : ℤ) : (Real.sqrt 2 : ℂ) ≠ k := by
  intro h
  have hr : Real.sqrt 2 = (k : ℝ) := by exact_mod_cast h
  have h₁ : (1 : ℤ) < k := by have h₁ := sqrt_two_real_bounds.1; rw [hr] at h₁; exact_mod_cast h₁
  have h₂ : k < (2 : ℤ) := by have h₂ := sqrt_two_real_bounds.2; rw [hr] at h₂; exact_mod_cast h₂
  omega

private theorem sqrt_two_sub_one_not_int_cast (k : ℤ) : (Real.sqrt 2 : ℂ) - 1 ≠ k := by
  intro h
  apply sqrt_two_not_int_cast (k + 1)
  push_cast
  linear_combination h

private theorem eventually_two_add_neg_one_cpow_slit (d : ℝ) :
    ∀ᶠ z : ℂ in 𝓝 1, 2 + (-1 : ℂ) ^ ((d : ℂ) * z) ∈ Complex.slitPlane := by
  have hc : Continuous (fun z : ℂ => 2 + Complex.exp (Complex.log (-1) * ((d : ℂ) * z))) := by fun_prop
  have hn : ‖Complex.exp (Complex.log (-1) * ((d : ℂ) * 1))‖ = 1 := by
    rw [Complex.norm_exp, Complex.log_neg_one]
    simp [Complex.mul_re]
  have hz : (2 + Complex.exp (Complex.log (-1) * ((d : ℂ) * 1)) : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    apply Or.inl
    have h : -‖Complex.exp (Complex.log (-1) * ((d : ℂ) * 1))‖ ≤
        (Complex.exp (Complex.log (-1) * ((d : ℂ) * 1))).re :=
      (abs_le.mp (Complex.abs_re_le_norm (Complex.exp (Complex.log (-1) * ((d : ℂ) * 1))))).1
    rw [hn] at h
    simpa using (show (0 : ℝ) < 2 + (Complex.exp (Complex.log (-1) * ((d : ℂ) * 1))).re by linarith)
  simpa only [Complex.cpow_def_of_ne_zero (show (-1 : ℂ) ≠ 0 by norm_num), mul_comm (Complex.log (-1)), Complex.mem_slitPlane_iff] using
    hc.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hz)

abbrev firstPhaseWrittenRatio : Expr := phaseMul otherExpRate (.pow firstExpRate (.int (-1)))

/-- Keep the printed ratio selector. The denominator is represented by the
existing function parameter `s`; the counterexample fixes it to the printed unit value. -/
def rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector : CalculusRule :=
  { rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitution with
    id := rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitution.id ++ "WithWrittenRatioSelector"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:95"
    conditions := [.or (.ge (.int (-1)) firstPhaseWrittenRatio) (.ge firstPhaseWrittenRatio (.int 1))] }

def rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector.heads : List HeadSemantics := []

/-- The written selector admits this irrational positive ratio but the
substituted residual has no value on its varying power cut. -/
theorem rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector_not_holds_complex :
    ¬ rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector.HoldsForAllExponentsWithHeads rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector.heads .complex := by
  intro h
  obtain ⟨B, _⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E : HeadInterpretation ℂ := { B with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex [] := by simp [HeadInterpretation.Admits]
  have H := (h.2 E hE).2.2
  let r := rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector
  change r.HoldsOnDomain _ _ _ _ r.body at H
  have hm : (Real.sqrt 2 : ℂ) * Complex.log (-1) * (Complex.log (-1))⁻¹ = ↑(Real.sqrt 2) := by
    rw [mul_assoc, mul_inv_cancel₀ log_neg_one_ne_zero, mul_one]
  have hratio := sqrt_two_real_bounds.1
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 2 ≠ 0 by linarith [hratio])
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl
    (releaseCutSample "g") 1 ?_ ?_ r.integrals[0] (by simp [r, rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector, rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitution]) ?_ H
  · intro c hc
    have hrr : c = .or (.ge (.int (-1)) firstPhaseWrittenRatio) (.ge firstPhaseWrittenRatio (.int 1)) :=
      List.mem_singleton.1 hc
    subst c
    apply Or.inr
    read_ratio_cut [releaseCutSample, E, log_neg_one_ne_zero, hm, hratio, hne, firstPhaseWrittenRatio,
      firstExpRate, otherExpRate]
  · filter_upwards [eventually_two_add_neg_one_cpow_slit 1] with z hz
    read_ratio_cut [r, rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector, rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitution, releaseCutSample,
      E, Complex.mem_slitPlane_iff, hz]
    exact Or.inl (by simpa [Complex.mem_slitPlane_iff] using hz)
  · have hs : (Real.sqrt 2 : ℂ) + (-1) = ↑(Real.sqrt 2) - 1 := by ring
    read_ratio_cut [r, rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector, rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitution, releaseCutSample, E,
      substitutedValueAtWithPowers, Complex.cpow_one, Complex.mem_slitPlane_iff, hm, hs,
      sqrt_two_not_int_cast, sqrt_two_sub_one_not_int_cast]

abbrev otherPhaseWrittenRatio : Expr := phaseMul firstExpRate (.pow otherExpRate (.int (-1)))

/-- Keep the printed ratio selector. The denominator is represented by the
existing function parameter `s`; the counterexample fixes it to the printed unit value. -/
def rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector : CalculusRule :=
  { rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitution with
    id := rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitution.id ++ "WithWrittenRatioSelector"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:96"
    conditions := [.or (.gt (.int (-1)) otherPhaseWrittenRatio) (.gt otherPhaseWrittenRatio (.int 1))] }

def rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector.heads : List HeadSemantics := []

/-- The written selector admits this irrational positive ratio but the
substituted residual has no value on its varying power cut. -/
theorem rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector_not_holds_complex :
    ¬ rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector.HoldsForAllExponentsWithHeads rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector.heads .complex := by
  intro h
  obtain ⟨B, _⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E : HeadInterpretation ℂ := { B with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex [] := by simp [HeadInterpretation.Admits]
  have H := (h.2 E hE).2.2
  let r := rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector
  change r.HoldsOnDomain _ _ _ _ r.body at H
  have hm : (Real.sqrt 2 : ℂ) * Complex.log (-1) * (Complex.log (-1))⁻¹ = ↑(Real.sqrt 2) := by
    rw [mul_assoc, mul_inv_cancel₀ log_neg_one_ne_zero, mul_one]
  have hratio := sqrt_two_real_bounds.1
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (show Real.sqrt 2 ≠ 0 by linarith [hratio])
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl
    (releaseCutSample "d") 1 ?_ ?_ r.integrals[0] (by simp [r, rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector, rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitution]) ?_ H
  · intro c hc
    have hrr : c = .or (.gt (.int (-1)) otherPhaseWrittenRatio) (.gt otherPhaseWrittenRatio (.int 1)) :=
      List.mem_singleton.1 hc
    subst c
    apply Or.inr
    read_ratio_cut [releaseCutSample, E, log_neg_one_ne_zero, hm, hratio, hne, otherPhaseWrittenRatio,
      firstExpRate, otherExpRate]
  · filter_upwards [eventually_two_add_neg_one_cpow_slit (Real.sqrt 2)] with z hz
    read_ratio_cut [r, rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector, rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitution, releaseCutSample,
      E, Complex.mem_slitPlane_iff, hz]
    exact Or.inl (by simpa [Complex.mem_slitPlane_iff] using hz)
  · have hs : (Real.sqrt 2 : ℂ) + (-1) = ↑(Real.sqrt 2) - 1 := by ring
    read_ratio_cut [r, rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector, rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitution, releaseCutSample, E,
      substitutedValueAtWithPowers, Complex.cpow_one, Complex.mem_slitPlane_iff, hm, hs,
      sqrt_two_not_int_cast, sqrt_two_sub_one_not_int_cast]



/-- Substitute the unwrapped logarithmic phase rather than exponentiating it. -/
def rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionOnLogPhase : CalculusRule :=
  { expBinomialOnLogPhase rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitution firstExpOffset firstExpRate firstPhaseResidual "OnLogPhase" with
    shape := .antiderivSubst
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:95"
    conditions := [.ne firstExpRate (.int 0)] }

theorem rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionOnLogPhase_holds_complex : rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionOnLogPhase.HoldsForAllExponents .complex :=
  rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormOnFirstLogPhase_holds_complex

/-- Tests of the written ratio force a nonzero denominator rate. The replacement
therefore applies independently of how the written denominator is selected. -/
theorem rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector_log_phase_applies_complex
    (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ)
    (h : (CoverageReading.complex E).SourceAt rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector env x) :
    (CoverageReading.complex E).AppliesAt rubi02_03Rule055ExpTimesPowerOfLinearInExpSubstitutionOnLogPhase env x := by
  have hc := h.1 (.or (.ge (.int (-1)) firstPhaseWrittenRatio) (.ge firstPhaseWrittenRatio (.int 1))) (List.mem_singleton_self _)
  have hd : HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex [] env firstPhaseWrittenRatio := by
    rcases hc with hc | hc
    · exact hc.2.1
    · exact hc.1
  refine ⟨?_, ?_⟩
  · intro c hm
    have hmem : c ∈ [.ne firstExpRate (.int 0)] := hm
    obtain rfl := List.mem_singleton.1 hmem
    refine ⟨hd.2.1, trivial, ?_⟩
    have hn := hd.2.2.2
    simpa [Expr.variesWith, Expr.varList, PrincipalDomain.complex, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, evalWithPowers, intValue?_eq_some_iff] using hn
  · exact h.2

/-- Substitute the unwrapped logarithmic phase rather than exponentiating it. -/
def rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionOnLogPhase : CalculusRule :=
  { expBinomialOnLogPhase rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitution otherExpOffset otherExpRate otherPhaseResidual "OnLogPhase" with
    shape := .antiderivSubst
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:96"
    conditions := [.ne otherExpRate (.int 0)] }

theorem rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionOnLogPhase_holds_complex : rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionOnLogPhase.HoldsForAllExponents .complex :=
  rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormOnOtherLogPhase_holds_complex

/-- Tests of the written ratio force a nonzero denominator rate. The replacement
therefore applies independently of how the written denominator is selected. -/
theorem rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector_log_phase_applies_complex
    (E : HeadInterpretation ℂ) (env : String → ℂ) (x : ℂ)
    (h : (CoverageReading.complex E).SourceAt rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionWithWrittenRatioSelector env x) :
    (CoverageReading.complex E).AppliesAt rubi02_03Rule056ExpTimesPowerOfLinearInExpSubstitutionOnLogPhase env x := by
  have hc := h.1 (.or (.gt (.int (-1)) otherPhaseWrittenRatio) (.gt otherPhaseWrittenRatio (.int 1))) (List.mem_singleton_self _)
  have hd : HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) .complex [] env otherPhaseWrittenRatio := by
    rcases hc with hc | hc
    · exact hc.2.1
    · exact hc.1
  refine ⟨?_, ?_⟩
  · intro c hm
    have hmem : c ∈ [.ne otherExpRate (.int 0)] := hm
    obtain rfl := List.mem_singleton.1 hmem
    refine ⟨hd.2.1, trivial, ?_⟩
    have hn := hd.2.2.2
    simpa [Expr.variesWith, Expr.varList, PrincipalDomain.complex, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, evalWithPowers, intValue?_eq_some_iff] using hn
  · exact h.2

end OSR.Rubi
