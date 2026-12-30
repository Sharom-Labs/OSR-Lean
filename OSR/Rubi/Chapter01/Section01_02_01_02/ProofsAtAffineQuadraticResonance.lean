module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules027To058WithPowersOfLinear
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsReductionsEquationVersion4_16Rules026To032WithPowersOfLinear
import OSR.Toolkit.ConditionWeakening

@[expose] public section

/-!
# When the written affine–quadratic selectors prevent resonance

The two list-edition reductions below require `m + p` to be an integer but `p` not to be one.
If `m + 2 p + 1` vanished, its equation would make `p` an integer. Thus the
extra denominator test follows from their written selectors in both domains.
The release formula omits the nonintegrality test. For that rule the guard
is necessary for the printed result, and a binomial split covers the entire
written domain.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem weighted_order_nonzero {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} {env : String → K}
    (hInt : ConditionHoldsWithPowers I P env (.int (.app2 .add (.var "m") (.var "p"))))
    (hNotInt : ConditionHoldsWithPowers I P env (.nint (.var "p"))) :
    ConditionHoldsWithPowers I P env
      (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)) := by
  obtain ⟨k, hk⟩ := hInt.2
  have hsum : env "m" + env "p" = (k : K) := (I.toInt?_eq _ _).1 hk
  refine ⟨⟨⟨trivial, ⟨trivial, trivial⟩⟩, trivial⟩, trivial, ?_⟩
  norm_num [evalWithPowers]
  intro hz
  apply hNotInt.2
  refine ⟨-k - 1, (I.toInt?_eq _ _).2 ?_⟩
  change env "p" = ((-k - 1 : ℤ) : K)
  push_cast
  linear_combination hz - hsum

/-- The unchanged written reduction with its full list-edition selectors. -/
def rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:29"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .int (.app2 .add (.var "m") (.var "p")),
      .gt (.app2 .add (.var "m") (.var "p")) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

private theorem conditions_29 {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} :
    ConditionsImply I P rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted.conditions
      rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReduction.conditions := by
  intro env h c hc
  have hd := weighted_order_nonzero (h _ (by simp [rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted] : .int (.app2 .add (.var "m") (.var "p")) ∈ rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted.conditions))
    (h _ (by simp [rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted] : .nint (.var "p") ∈ rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted.conditions))
  simp only [rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  all_goals first | exact hd | exact h _ (by simp [rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted])

/-- The written real selectors already ensure that the order divisor is nonzero. -/
theorem rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted_holds_real :
    rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <|
    ReductionHoldsForAllExponents.of_implied_conditions conditions_29
      (rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.real)

/-- The same integer obstruction to resonance applies over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted_holds_complex :
    rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    ReductionHoldsForAllExponents.of_implied_conditions conditions_29
      (rubi01_02_01_02Version4_16Rule029LinearPowerTimesQuadraticPowerReduction_holds_of_laws InterpretationLaws.complex)

/-- The unchanged written reduction with its full list-edition selectors. -/
def rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:30"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .nint (.var "p"),
      .int (.app2 .add (.var "m") (.var "p")),
      .gt (.app2 .add (.var "m") (.var "p")) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

private theorem conditions_30 {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} :
    ConditionsImply I P rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.conditions
      rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReduction.conditions := by
  intro env h c hc
  have hd := weighted_order_nonzero (h _ (by simp [rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted] : .int (.app2 .add (.var "m") (.var "p")) ∈ rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.conditions))
    (h _ (by simp [rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted] : .nint (.var "p") ∈ rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.conditions))
  simp only [rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  all_goals first | exact hd | exact h _ (by simp [rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted])

/-- The written real selectors already ensure that the order divisor is nonzero. -/
theorem rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_holds_real :
    rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <|
    ReductionHoldsForAllExponents.of_implied_conditions conditions_30
      (rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real)

/-- The same integer obstruction to resonance applies over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_holds_complex :
    rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <|
    ReductionHoldsForAllExponents.of_implied_conditions conditions_30
      (rubi01_02_01_02Version4_16Rule030LinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex)

section

open OSR.FractionalPower.RealCounterexample OSR.Toolkit.BinomialOrderSplitting Filter Topology

/-- The release reduction does not ask that `p` be nonintegral. -/
def rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:32"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .int (.app2 .add (.var "m") (.var "p")),
      .gt (.app2 .add (.var "m") (.var "p")) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

def rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, b = 3, m = 3, p = -2`, other scalars one, the two source
bases are regular near one but the weighted-order divisor vanishes. -/
theorem rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted.heads .real := by
  let r := rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "b" ∨ k = "m" then 3 else if k = "p" then -2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction] at hi
    rcases hi with rfl
    rfl
  · real_defined [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hU : ∀ᶠ u : ℝ in 𝓝 1, 0 < 1 + u :=
      (show ContinuousAt (fun u : ℝ => 1 + u) 1 by fun_prop).eventually_mem (isOpen_Ioi.mem_nhds (by norm_num))
    have hQ : ∀ᶠ u : ℝ in 𝓝 1, 0 < 2 + 3 * u + u ^ 2 :=
      (show ContinuousAt (fun u : ℝ => 2 + 3 * u + u ^ 2) 1 by fun_prop).eventually_mem (isOpen_Ioi.mem_nhds (by norm_num))
    filter_upwards [hU, hQ] with u hU hQ
    real_defined [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hU, hQ, hU.ne', hQ.ne']
  · intro Φ
    real_defined [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, b = 3, m = 3, p = -2`, other scalars one, the two source
bases are regular near one but the weighted-order divisor vanishes. -/
theorem rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted.heads .complex := by
  let r := rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "b" ∨ k = "m" then 3 else if k = "p" then -2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction] at hi
    rcases hi with rfl
    rfl
  · complex_defined [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · have hU : ∀ᶠ u : ℂ in 𝓝 1, 1 + u ∈ Complex.slitPlane :=
      (show ContinuousAt (fun u : ℂ => 1 + u) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hQ : ∀ᶠ u : ℂ in 𝓝 1, 2 + 3 * u + u ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun u : ℂ => 2 + 3 * u + u ^ 2) 1 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hU, hQ] with u hU hQ
    complex_defined [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hU, hQ, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    complex_defined [r, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted, rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- Lower the affine power and split its constant and linear terms. -/
def rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionAsPrinted with id := rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReduction.id}
    (.left .factor (.pow (.app2 .add (binomial "a" "b" (.var "x"))
      (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) "d" "e" (.var "x") (.var "m")

def rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The split needs no additional real condition or excluded point. -/
theorem rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionByBinomialOrderSplitting_holds_real :
    rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split needs no additional complex condition or excluded point. -/
theorem rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionByBinomialOrderSplitting_holds_complex :
    rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule032LinearPowerTimesQuadraticPowerReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

end

end OSR.Rubi
