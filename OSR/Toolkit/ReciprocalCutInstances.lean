module

public import OSR.Toolkit.AnalyticPowerExpressions
import OSR.Toolkit.BranchCuts

@[expose] public section
noncomputable section

/-! # Witnesses on the cut of reciprocal powers -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower Filter Topology

def reciprocalCutHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

def reciprocalCutEnv (s : String) : ℂ :=
  if s = "n" then 2 else if s = "mn" then -2 else if s = "mn2" then -4 else
    if s = "p" || s = "q" then 3 / 2 else if s = "m" then 3 else 1

/-- The sample satisfies the parameter conditions and is locally inside the domain
with the normalized polynomial's cut still in force. -/
def ReciprocalCutInstance (r : CalculusRule) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P reciprocalCutEnv c) ∧
    ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers I P (Function.update reciprocalCutEnv "x" v)
      (undefinedOnBranchCutsOf r.body r.offCutComplex)

/-- Pointwise definedness and the retained slit-plane test suffice for the witness. -/
theorem reciprocal_cut_instance_of_defined {r : CalculusRule} {e : Expr} (hc : r.offCutComplex = [e])
    (hb : AnalyticPowerExpression "x" r.body) (he : AnalyticPowerExpression "x" e) :
    let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
    let P := PowerExtension.complexWithHeads reciprocalCutHeads
    let ρ := Function.update reciprocalCutEnv "x" (-1)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P reciprocalCutEnv c) →
    DefinedWithPowers I P ρ r.body → DefinedWithPowers I P ρ e → evalWithPowers I P ρ e ∈ Complex.slitPlane →
    ReciprocalCutInstance r := by
  intro I P ρ hcs hF hE hv
  refine ⟨hcs, ?_⟩
  obtain ⟨ha, hd⟩ := he.local_complex reciprocalCutEnv (-1) hE
  filter_upwards [(hb.local_complex reciprocalCutEnv (-1) hF).2, hd,
    ha.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hv)] with v hb he hv
  refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hb, ?_⟩
  intro a ha
  rw [hc] at ha
  obtain rfl := List.mem_singleton.1 ha
  exact ⟨he, hv⟩

macro "reciprocal_cut_sample" " [" v:Lean.Parser.Tactic.simpLemma "," r:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  (apply reciprocal_cut_instance_of_defined rfl (by analytic_power_expression) (by analytic_power_expression)
   all_goals
    norm_num [$v, $r, reciprocalCutHeads, reciprocalCutEnv, ConditionHoldsWithPowers, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Complex.cpow_neg,
      Complex.cpow_two, Complex.cpow_ofNat, Complex.cpow_one, Complex.cpow_natCast, Function.update] <;>
    (repeat' apply And.intro) <;> first
    | (refine ⟨2, ?_⟩; norm_num; done)
    | (refine ⟨-2, ?_⟩; norm_num; done)
    | (refine ⟨3, ?_⟩; norm_num; done)
    | (refine ⟨4, ?_⟩; norm_num; done)
    | (refine ⟨-4, ?_⟩; norm_num; done)))

end OSR.Toolkit
