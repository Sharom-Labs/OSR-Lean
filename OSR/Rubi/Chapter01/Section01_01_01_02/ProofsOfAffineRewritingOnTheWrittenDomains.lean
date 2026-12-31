module

public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To003WithFunctionFactor
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules025To050AndUnreleasedRule040AndVersion4_16Rules016To032
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-!
# Real affine rewrites on the written source domain

A negative scale can leave the source regular while removing the real
value of a residual power. The order split avoids the scale entirely.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting Filter Topology

private theorem half_not_int (k : ℤ) : (1 / 2 : ℝ) ≠ k := by
  intro h
  have he : (2 : ℝ) * k = 1 := by linarith
  have hi : (2 : ℤ) * k = 1 := by exact_mod_cast he
  omega

private theorem neg_half_not_int (k : ℤ) : (-(1 / 2) : ℝ) ≠ k := by
  intro h
  exact half_not_int (-k) (by simpa using congrArg Neg.neg h)

/-- The written reduction before taking a real logarithm of the scale. -/
def rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors : CalculusRule :=
  {rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor with
    id := "integration.rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:3"
    offCutReal := []
    offCutComplex := []
    excluded := []
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0)]
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.int (-1)))) (.var "I1"))
    integrals := [("I1", (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.var "n")))))] }

def rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors.heads : List HeadSemantics := []

/-- A regular source point gives a negative base at a half-integral residual order. -/
theorem rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := { HeadInterpretation.none with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real [] := by simp [HeadInterpretation.Admits]
  have hh := h.2 E hE
  revert hh
  let r := rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "c" ∨ s = "d" ∨ s = "n" then -1 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors, List.head!]) ?_
  · real_defined [r, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting, env, Function.update,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, E,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff, List.head!, half_not_int, not_exists]
  · have hA : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hB : ∀ᶠ x : ℝ in 𝓝 1, -1 + -1 * x ≠ 0 :=
      (show ContinuousAt (fun x : ℝ => -1 + -1 * x) 1 by fun_prop).eventually_mem (isOpen_compl_singleton.mem_nhds (by norm_num))
    filter_upwards [hA, hB] with x hA hB
    have hi : ∃ j : ℤ, (-1 : ℝ) = j := ⟨-1, by norm_num⟩
    real_defined [r, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting, env, Function.update,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, E,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff, List.head!, hA, hB]
    exact Or.inr ⟨by simpa using hB, hi⟩
  · real_defined [r, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting, env, Function.update,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, E,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff, List.head!, half_not_int, neg_half_not_int, not_exists]

/-- Split the order without multiplying the residual base by a signed scale. -/
def rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors (.right (.app2 .mul (.fn "u" (.args [.var "x"])) (.pow (binomial "a" "b" (.var "x")) (.var "m"))) .factor) "c" "d" (.var "x") (.var "n")

def rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectorsByBinomialOrderSplitting.heads], fun E _ =>
    splitOrder_reduction (PowerDerivativeLaws.realWithHeads E) _ _ _ _ _ _ rfl rfl rfl rfl⟩

/-- The written reduction before taking a real logarithm of the scale. -/
def rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors : CalculusRule :=
  {rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting with
    id := "integration.rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:32"
    offCutReal := []
    offCutComplex := []
    excluded := []
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .nint (.var "m"),
      .nint (.var "n"),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .int (.fn "k" (.args [(.var "n")]))]
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")]))))) (.pow (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.fn "k" (.args [(.var "n")]))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.fn "k" (.args [(.var "n")])))))) (.int (-1)))) (.var "I1"))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "x")) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1))))) (.var "n"))))] }

def rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors.heads : List HeadSemantics := []

/-- A regular source point gives a negative base at a half-integral residual order. -/
theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := { HeadInterpretation.ofList [] with fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real [] := by simp [HeadInterpretation.Admits]
  have hh := h.2 E hE
  revert hh
  let r := rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" ∨ s = "n" then 1 / 2 else if s = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_
    r.integrals.head! (by simp [r, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors, List.head!]) ?_
  · real_defined [r, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting, env, Function.update,
      FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, half_not_int, not_exists, E, HeadInterpretation.ofList, DefinedArgumentsWithPowers, evalArgumentsWithPowers]
  · have hA : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hB : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + 2 * x :=
      (show ContinuousAt (fun x : ℝ => 1 + 2 * x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [hA, hB] with x hA hB
    real_defined [r, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting, env, Function.update,
      FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hA, hB]
  · real_defined [r, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting, env, Function.update,
      FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, half_not_int, neg_half_not_int, not_exists]

/-- Split the order without multiplying the residual base by a signed scale. -/
def rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors with conditions := rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors.conditions.dropLast} (.right (.pow (binomial "a" "b" (.var "x")) (.var "m")) .factor) "c" "d" (.var "x") (.var "n")

def rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split introduces no condition or cut on the written source. -/
theorem rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors [] [rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  let E : HeadInterpretation ℝ := { HeadInterpretation.none with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real [] := by simp [HeadInterpretation.Admits]
  let r := rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" then 1 / 2 else if s = "c" ∨ s = "d" ∨ s = "n" then -1 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting, env, Function.update,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, E,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff, List.head!, half_not_int, not_exists]
  · simp only [CoverageReading.real]
    have hA : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hB : ∀ᶠ x : ℝ in 𝓝 1, -1 + -1 * x ≠ 0 :=
      (show ContinuousAt (fun x : ℝ => -1 + -1 * x) 1 by fun_prop).eventually_mem (isOpen_compl_singleton.mem_nhds (by norm_num))
    filter_upwards [hA, hB] with x hA hB
    have hi : ∃ j : ℤ, (-1 : ℝ) = j := ⟨-1, by norm_num⟩
    real_defined [r, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingOnWrittenSelectors, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewritingFunctionFactor, rubi01_01_01_02Rule003FunctionTimesTwoLinearPowersRewriting, env, Function.update,
      FieldInterpretation.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, E,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff, List.head!, hA, hB]
    exact Or.inr ⟨by simpa using hB, hi⟩
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The split introduces no condition or cut on the written source. -/
theorem rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors [] [rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  let E : HeadInterpretation ℝ := { HeadInterpretation.ofList [] with fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real [] := by simp [HeadInterpretation.Admits]
  let r := rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors
  let env : String → ℝ := fun s => if s = "m" ∨ s = "n" then 1 / 2 else if s = "d" then 2 else 1
  refine ⟨by simp, ?_, ⟨E, env, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [r, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting, env, Function.update,
      FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, half_not_int, not_exists, E, HeadInterpretation.ofList, DefinedArgumentsWithPowers, evalArgumentsWithPowers]
  · simp only [CoverageReading.real]
    have hA : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + x :=
      (show ContinuousAt (fun x : ℝ => 1 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    have hB : ∀ᶠ x : ℝ in 𝓝 1, 0 < 1 + 2 * x :=
      (show ContinuousAt (fun x : ℝ => 1 + 2 * x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [hA, hB] with x hA hB
    real_defined [r, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewritingOnWrittenSelectors, rubi01_01_01_02Version4_16Rule032TwoLinearPowersRewriting, env, Function.update,
      FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, List.head!, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hA, hB]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, fun c hc => h.1 c (List.mem_of_mem_dropLast hc), h.2⟩

end OSR.Rubi
