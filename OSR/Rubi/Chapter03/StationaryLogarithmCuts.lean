module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Toolkit.MonomialLogCut
import OSR.FractionalPower.PrincipalValues.ThinCuts
import OSR.Toolkit.BranchCuts

@[expose] public section

/-! # A stationary logarithm cannot have an explicit thin cut

The principal logarithm is defined at a nonzero constant on the negative real ray.
But putting a syntactically varying expression on the rule's explicit cut list
is a separate claim: the cut must leave a dense set of points near each point
in the domain. For a stationary expression on its cut it leaves no point at all.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {E : HeadInterpretation ℂ}
local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "P" => PowerExtension.complexWithHeads E

private theorem listed_cut_slit {varying : List String} {ρ : String → ℂ} {F : Expr}
    {es : List Expr} {z : Expr} (hz : z ∈ es) (hv : z.variesWith varying = true)
    (h : HasValueOffCuts J P .complex varying ρ (undefinedOnBranchCutsOf F es)) :
    evalWithPowers J P ρ z ∈ Complex.slitPlane := by
  induction es with
  | nil => simp at hz
  | cons a es ih =>
    change HasValueOffCuts J P .complex varying ρ (undefinedOnBranchCutsOf F es) ∧
      HasValueOffCuts J P .complex varying ρ (.app2 .mul (.int 0) (.pow a (.app2 .div (.int 1) (.int 2)))) at h
    rcases List.mem_cons.1 hz with rfl | hm
    · have hp := h.2.2.2.2
      simp only [hv, evalWithPowers, Int.cast_one, Int.cast_ofNat] at hp
      refine (complex_power_half_defined_iff_mem_slitPlane _).1 (hp.resolve_left fun ⟨_, k, hk, _⟩ => ?_)
      exact one_half_ne_int k (((J).toInt?_eq _ _).1 hk)
    · exact ih hm h.1

/-- An explicit cut that is everywhere on the negative real ray disproves the thin-cut claim
    if the uncut integrand has a value in a neighborhood. -/
theorem not_holdsForAllExponentsWithHeads_of_stationary_cut {r : CalculusRule} {hs : List HeadSemantics}
    (hE : E.Admits HeadSemantics.complex hs)
    (env : String → ℂ) (t : ℂ) {z : Expr} (hz : z ∈ r.offCutComplex)
    (hv : z.variesWith r.varyingVariables = true)
    (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues J P .complex env c)
    (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts J P .complex r.varyingVariables (Function.update env r.x v) r.body)
    (hcut : ∀ v, evalWithPowers J P (Function.update env r.x v) z ∉ Complex.slitPlane) :
    ¬ r.HoldsForAllExponentsWithHeads hs .complex := by
  intro h
  have hf := (h.2 E hE).1 (by rintro he; simp [he] at hz) env hc t hF
  have hempty (s : ℂ) : ¬ (∀ᶠ v in 𝓝 s, HasValueOffCuts J P .complex r.varyingVariables
      (Function.update env r.x v) (undefinedOnBranchCutsOf r.body r.offCutComplex)) :=
    fun he => hcut s (listed_cut_slit hz hv he.self_of_nhds)
  exact (hf.mono fun s hs => hempty s hs) (Eventually.of_forall fun _ => not_false)

/-- At exponent zero, a monomial logarithm's argument is a constant even though its expression mentions `x`. -/
theorem monomialLogArgument_not_slit_at_zero_order (env : String → ℂ) (hn : env "n" = 0)
    (hc : env "c" ∉ Complex.slitPlane) (v : ℂ) :
    evalWithPowers J P (Function.update env "x" v) monomialLogArgument ∉ Complex.slitPlane := by
  simpa [monomialLogArgument, evalWithPowers, PowerExtension.complexWithHeads, hn, Complex.cpow_zero] using hc

/-- Sample for the weighted monomial parts rules: the weight's affine or binomial
    base is one and the log argument is minus one. -/
def stationaryMonomialSample (s : String) : ℂ :=
  if s = "c" then -1 else if s = "n" ∨ s = "e" then 0 else 1

/-- All parts rules with just this chart have the same counterexample once the
    integrand is shown to be defined near one. -/
theorem not_holds_of_stationary_monomial_sample {r : CalculusRule} {hs : List HeadSemantics}
    (hheads : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hx : r.x = "x") (hcond : r.conditions = [monomialLogChart])
    (hz : monomialLogArgument ∈ r.offCutComplex) (hv : monomialLogArgument.variesWith r.varyingVariables = true)
    (hF : ∀ E : HeadInterpretation ℂ, ∀ᶠ v : ℂ in 𝓝 1,
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex r.varyingVariables (Function.update stationaryMonomialSample r.x v) r.body) :
    ¬ r.HoldsForAllExponentsWithHeads hs .complex := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ hheads
  refine not_holdsForAllExponentsWithHeads_of_stationary_cut hE stationaryMonomialSample 1 hz hv ?_ (hF E) ?_
  · intro cond hm
    rw [hcond] at hm
    obtain rfl := List.mem_singleton.mp hm
    norm_num [monomialLogChart, ConditionHoldsWithPrincipalValues, HasValueOffCuts, Expr.variesWith,
      Expr.varList, PrincipalDomain.complex, evalWithPowers, stationaryMonomialSample]
  · rw [hx]
    exact monomialLogArgument_not_slit_at_zero_order stationaryMonomialSample (by simp [stationaryMonomialSample])
      (by norm_num [stationaryMonomialSample, Complex.slitPlane])

/-- The scale is unrestricted when the monomial logarithm argument moves. -/
def conditionalMonomialLogCut : Condition :=
  .or (.ne (.var "n") (.int 0)) (.offCutComplex (.var "c"))

/-- A point on the moving chart for the negative scale `c=-1`: `c*x^n=1` at `x=-1`. -/
def movingMonomialSample (s : String) : ℂ :=
  if s = "c" then -1 else if s = "e" then 0 else 1

def MovingMonomialLogInstance (r : CalculusRule) (hs : List HeadSemantics) : Prop :=
  ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs →
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex movingMonomialSample c) ∧
    (∀ᶠ v in 𝓝 (-1 : ℂ), HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex r.varyingVariables
      (Function.update movingMonomialSample r.x v) (undefinedOnBranchCutsOf r.body r.offCutComplex))

theorem movingMonomialLogInstance_of_domain {r : CalculusRule} {hs : List HeadSemantics}
    (hx : r.x = "x") (hc : r.conditions = [conditionalMonomialLogCut]) (he : r.offCutComplex = [monomialLogArgument])
    (hF : ∀ E : HeadInterpretation ℂ, ∀ᶠ v in 𝓝 (-1 : ℂ),
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex r.varyingVariables (Function.update movingMonomialSample r.x v) r.body) :
    MovingMonomialLogInstance r hs := by
  intro E _
  refine ⟨?_, ?_⟩
  · rw [hc]
    intro c hm
    obtain rfl := List.mem_singleton.mp hm
    left
    norm_num [conditionalMonomialLogCut, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      evalWithPowers, movingMonomialSample]
  · have hV : ∀ᶠ v : ℂ in 𝓝 (-1), -v ∈ Complex.slitPlane :=
      (continuous_neg.continuousAt (x := (-1 : ℂ))).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp))
    filter_upwards [hF E, hV] with v hbody hv
    rw [he]
    refine hasValueOffCuts_undefinedOnBranchCutsOf hbody fun e hm => ?_
    obtain rfl := List.mem_singleton.mp hm
    rw [hx]
    refine ⟨?_, by simpa [monomialLogArgument, evalWithPowers, movingMonomialSample,
      PowerExtension.complexWithHeads, Complex.cpow_one] using hv⟩
    have hn : v ≠ 0 := fun h => Complex.slitPlane_ne_zero hv (neg_eq_zero.mpr h)
    simp [monomialLogArgument, HasValueOffCuts, evalWithPowers, movingMonomialSample,
      PowerExtension.complexWithHeads, Expr.variesWith, Expr.varList, PrincipalDomain.complex, Expr.closed, hn]
    split
    · exact Or.inr ⟨1, Int.cast_one.symm⟩
    · trivial

/-- Evaluate algebraic weights in the two monomial-logarithm samples. -/
macro "monomial_parts_domain" "with" sample:Lean.Parser.Tactic.simpLemma "near" point:term:max "[" rs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    intro E
    have hnear : ∀ᶠ v : ℂ in 𝓝 $point, v ≠ 0 := IsOpen.eventually_mem isOpen_ne (by norm_num)
    filter_upwards [hnear] with v hv
    simp [$rs,*, HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith,
      Expr.varList, evalWithPowers, $sample:simpLemma, Expr.closed, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.cpow_one, hv,
      PrincipalDomain.complex]
    repeat' apply And.intro
    all_goals
      first
      | exact Or.inr ⟨1, Int.cast_one.symm⟩
      | exact Or.inr ⟨0, Int.cast_zero.symm⟩
      | exact Or.inr (Or.inr ⟨-1, by norm_num⟩)
      | assumption))

/-- Evaluate affine and quadratic weights in the stationary samples near one. -/
macro "stationary_weight_domain" "with" sample:ident "[" rs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    have hnear : ∀ᶠ v : ℂ in 𝓝 (1 : ℂ), v ≠ 0 := IsOpen.eventually_mem isOpen_ne (by norm_num)
    have hlin : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ≠ 0 := by
      have h : (1 : ℂ) + 1 ≠ 0 := by norm_num
      exact ((continuous_const.add continuous_id).continuousAt (x := (1 : ℂ))).eventually_mem
        (isOpen_ne.mem_nhds h)
    have hI2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
    have hIn : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
    filter_upwards [hnear, hlin] with v hv hlin'
    simp [$rs,*, HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith,
      Expr.varList, evalWithPowers, $sample:ident, Expr.closed, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_zero, Complex.cpow_one, hv,
      PrincipalDomain.complex, ComplexFunctions.sqrt, Int.cast_ofNat, Int.cast_neg, Int.cast_one]
    repeat' apply And.intro
    all_goals
      first
      | exact Or.inr ⟨1, Int.cast_one.symm⟩
      | exact Or.inr ⟨hlin', 1, Int.cast_one.symm⟩
      | exact Or.inr ⟨hlin', 0, Int.cast_zero.symm⟩
      | exact Or.inl ⟨2, hI2⟩

      | exact Or.inl ⟨2, hI2, by omega⟩
      | exact Or.inl ⟨-1, hIn, fun _ => hlin'⟩
      | exact Or.inl ⟨-1, hIn, fun _ => pow_ne_zero _ hlin'⟩
      | exact Or.inr ⟨0, Int.cast_zero.symm⟩
      | exact Or.inr ⟨-3, by norm_num⟩
      | exact Or.inr (Or.inr ⟨-1, by norm_num⟩)
      | assumption))

end OSR.Rubi
