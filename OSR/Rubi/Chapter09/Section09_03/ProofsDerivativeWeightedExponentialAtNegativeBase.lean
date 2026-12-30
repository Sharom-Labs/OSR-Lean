module

public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the nonzero derivative quotient and the nonunit exponential base, but do not require a real logarithm. -/
def rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted : CalculusRule := { rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm with
  id := rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.id ++ "AsPrinted"
  legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:24"
  conditions := rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.conditions.take 2 }

def rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted.heads : List HeadSemantics := rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads

/-- On a nonpositive real exponential base every defined exponent is integral. -/
def rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAtNonpositiveBase : CalculusRule := { rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted with
  id := rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.id ++ "AtNonpositiveBase"
  legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:24"
  conditions := [.ge (.int 0) (.var "F")]
  result := .int 0 }

def rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAtNonpositiveBase.heads : List HeadSemantics := rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads

private theorem eventually_const_of_integral_values {V : ℝ → ℝ} {t : ℝ} (h : ContinuousAt V t)
    (hZ : ∀ᶠ x in 𝓝 t, ∃ j : ℤ, V x = j) : V =ᶠ[𝓝 t] fun _ => V t := by
  obtain ⟨j, hj⟩ := hZ.self_of_nhds
  have hlt : ∀ᶠ x in 𝓝 t, V x < V t + 1 := h.eventually_lt_const (by linarith)
  have hgt : ∀ᶠ x in 𝓝 t, V t - 1 < V x := h.eventually_const_lt (by linarith)
  filter_upwards [hZ,hlt,hgt] with x ⟨k,hk⟩ a b
  rw [hk,hj] at a b ⊢
  have a' : k < j+1 := by exact_mod_cast a
  have b' : j-1 < k := by exact_mod_cast b
  congr 1
  omega

/-- Differentiability forces a locally integer-valued exponent to be constant, hence its derivative vanishes. -/
theorem rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAtNonpositiveBase_holds_real : rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAtNonpositiveBase.HoldsForAllExponentsWithHeads rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAtNonpositiveBase.heads .real := by
  refine ⟨by simp [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAtNonpositiveBase.heads, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads, AllHeadsHaveMeaning, Heads.derivative], fun E hE => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAtNonpositiveBase.heads, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads]) hE
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  rw [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAtNonpositiveBase, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm] at hc hF ⊢
  read_powers at hc hF ⊢
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hc
  have k := (rd.near (f := "v") (hF.mono fun v hv => ⟨hv.2.1, hv.1.2⟩)).self_of_nhds
  have hZ : ∀ᶠ w in 𝓝 t, ∃ j : ℤ, E.fn "v" [w] = j := hF.mono fun w hw => by
    rcases hw.2.2 with hpos | hZ
    · exact (not_lt_of_ge (hc.elim le_of_lt (fun h => le_of_eq h.symm)) hpos).elim
    · exact hZ.2
  have hz := k.unique ((hasDerivAt_const t (E.fn "v" [t])).congr_of_eventuallyEq
    (eventually_const_of_integral_values k.continuousAt hZ))
  refine ⟨fun _ => 0, 0, hasDerivAt_const _ _, ?_, .of_forall fun _ => rfl⟩
  rw [hz, mul_zero, zero_mul]

private def exponentPlateau (x : ℝ) : ℝ := 2 + (max 0 (x - 1))^2
private def plateauParameters (s : String) : ℝ := if s = "F" then -1 else 1

private theorem plateau_witness : ∃ E : HeadInterpretation ℝ,
    E.Admits HeadSemantics.real rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted.heads ∧ (CoverageReading.real E).SourceAt rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted plateauParameters 0 := by
  have hh : AllHeadsHaveMeaning HeadSemantics.real rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted.heads := by
    simp [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted.heads, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads, AllHeadsHaveMeaning, Heads.derivative]
  obtain ⟨D, hD⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hh
  let E : HeadInterpretation ℝ := { D with fn := fun _ a => exponentPlateau (a.headD 0), fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted.heads := by
    intro H hH m hm
    cases m <;> exact hD _ hH _ hm
  have rd := derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted.heads, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads]) hE
  refine ⟨E, hE, ?_, ?_⟩
  · intro C hC
    simp only [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> norm_num [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, plateauParameters]
  · filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    have dc : HasDerivAt exponentPlateau 0 t := by
      refine (hasDerivAt_const t (2 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds ht] with w hw
      simp [exponentPlateau, max_eq_left (by linarith : w - 1 ≤ 0)]
    have bd : E.bindDefined ⟨"calculus1", "diff"⟩ [⟨exponentPlateau, fun _ => True⟩] [t] :=
      (rd.dom _ _).mpr ⟨.of_forall fun _ => trivial, dc.differentiableAt⟩
    norm_num [CoverageReading.real, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm, E, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalBodiesAsFunctionsWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, plateauParameters, PowerExtension.realWithHeads, PowerExtension.real,
      exponentPlateau, max_eq_left (by linarith : t - 1 ≤ 0),
      DefinedSomewhere, evalBodies, evalBodiesAsFunctions, Defined, DefinedArguments, eval, evalArguments]
    exact ⟨bd, 2, by norm_num⟩

/-- With `F=-1`, `q=1` and a differentiable integer plateau at the sample point,
the derivative-weighted source is defined but the displayed real logarithm is not. -/
theorem rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted_not_holds_real : ¬ rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE, hs⟩ := plateau_witness
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted) rfl plateauParameters 0 hs.1 hs.2 ?_ (h.2 E hE)
  norm_num [CoverageReading.real, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, plateauParameters]

/-- Positive-base and nonpositive-base primitives cover the entire written real source. -/
theorem rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted_covered_by_variants_real : rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted.CoveredByVariants rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted.heads [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAtNonpositiveBase] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · obtain ⟨E,hE,h⟩ := plateau_witness
    exact ⟨E,plateauParameters,0,hE,h⟩
  · intro E _ env t hs
    have hF := hs.1
    simp [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAsPrinted, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm, CoverageReading.real, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hF
    rcases le_or_gt (env "F") 0 with h | h
    · refine ⟨rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAtNonpositiveBase, by simp, ?_, hs.2⟩
      simp [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormAtNonpositiveBase, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, h]
      exact (lt_or_eq_of_le h).imp_right Eq.symm
    · exact ⟨rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm, by simp, by
        simpa [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, h] using hF, hs.2⟩

end OSR.Rubi
