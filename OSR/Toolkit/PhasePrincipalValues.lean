module

public import OSR.FractionalPower.PrincipalValues.ConstantsOffCuts
public import OSR.Heads.Atan2
import OSR.FractionalPower.PrincipalValues.RulesWithConstantsOffCuts
import OSR.Toolkit.Phase

@[expose] public section

/-! # Principal values for the constant radius in phase-angle rules -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A phase-angle condition already keeps the associated constant radius off its cut. -/
theorem holds_complex_of_defined_phase_angle {r : CalculusRule} {a b : String}
    (hshape : r.shape ≠ .limit)
    (hphase : .defined (.head ⟨"rubi1", "Atan2"⟩ (.args [.var a, .var b])) ∈ r.conditions)
    (hbase : ∀ q ∈ r.constantBases, q = .app2 .add (.pow (.var a) (.int 2)) (.pow (.var b) (.int 2)))
    (hvar : ∀ e ∈ r.offCutComplex, e.variesWith r.varyingVariables = true)
    (h : r.HoldsOffAllCutsWithHeads [Heads.atan2] .complex) :
    r.HoldsForAllExponentsWithHeads [Heads.atan2] .complex := by
  refine ⟨h.1, fun E hE => ?_⟩
  let J := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let C (env : String → ℂ) := ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues J P .complex env c
  have hoff {env : String → ℂ} (hc : C env) {q : Expr} (hq : q ∈ r.constantBases) :
      evalWithPowers J P env q ∈ Complex.slitPlane ∨ evalWithPowers J P env q = 0 := by
    have hd : E.headDefined ⟨"rubi1", "Atan2"⟩ [env a, env b] := (hc _ hphase).2
    have hdom := (PhaseAngleLaws.complex hE).dom (env a) (env b) hd
    rw [hbase q hq]
    simpa [J, P, evalWithPowers, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast] using hdom.1.2
  have hc' {env : String → ℂ} (hc : C env) : ∀ c ∈ r.conditions, ConditionHoldsWithPowers J P env c :=
    fun c hm => conditionHoldsWithPowers_of_constantBases (fun q hq => hoff hc
      (List.mem_append_left _ (List.mem_flatMap.2 ⟨c, hm, hq⟩))) (hc c hm)
  have hb : ∀ q ∈ (undefinedOnBranchCutsOf r.body r.offCutComplex).constantBases r.varyingVariables,
      q ∈ r.constantBases := fun q hq =>
    match mem_constantBases_undefinedOnBranchCutsOf hq with
    | .inl h => mem_constantBases_of_body h
    | .inr (.inl h) => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h))
    | .inr (.inr ⟨e, he, h⟩) => by simp [hvar e he] at h
  have hd {env : String → ℂ} (hc : C env) {e : Expr}
      (he : ∀ q ∈ e.constantBases r.varyingVariables, q ∈ r.constantBases) (v : ℂ) :
      HasValueOffCuts J P .complex r.varyingVariables (Function.update env r.x v) e →
        DefinedWithPowers J P (Function.update env r.x v) e :=
    (definedWithPowers_of_constantBases e fun q hq => by
      have hv := variesWith_of_mem_constantBases e hq
      rw [eval_eq_of_not_mem E fun hm => by
        rw [Expr.variesWith, List.any_eq_false] at hv
        exact hv _ hm (by simp [CalculusRule.varyingVariables])]
      exact hoff hc (he q hq)).1
  have hl := PrincipalValueLaws.complexWithHeads E
  obtain ⟨h₁, h₂, h₃⟩ := holdsOffBranchCutsWithPowers_iff.1 (h.2 E hE)
  refine ⟨fun hn env hc t ht => ?_, fun env hc t ht e he => ?_, holdsOnDomain_mono_of_conditions hshape
    (fun _ hc => hd hc (fun q hq => ?_)) (fun _ hc => hc' hc)
    (fun _ _ _ => hasValueOffCuts_of_definedWithPowers hl _) h₃⟩
  · exact (h₁ hn env (hc' hc) t (ht.mono fun v => hd hc (fun _ => mem_constantBases_of_body) v)).mono
      fun _ hh => hh.mono fun _ => hasValueOffCuts_of_definedWithPowers hl _
  · exact (h₂ env (hc' hc) t (ht.mono fun v => hd hc hb v) e he).mono
      fun _ => And.imp_left (hasValueOffCuts_of_definedWithPowers hl _)
  · exact (mem_constantBases_undefinedAtZerosOf hq).elim (hb q)
      (fun hq => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hq)))

end OSR.Toolkit
