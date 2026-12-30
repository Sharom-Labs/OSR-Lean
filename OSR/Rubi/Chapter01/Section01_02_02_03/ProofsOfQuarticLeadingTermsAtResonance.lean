module

public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules028To063OfQuadraticBinomialTimesOrOverSqrtQuartic
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-! # Written quartic reductions and a division-free split of the quadratic factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open OSR.Toolkit.BinomialOrderSplitting

/-- The written result and residuals on the source domain, with the written selectors. -/
def rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction with
    id := "integration.rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:30"
    excluded := []
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .int (.var "q"),
      .gt (.var "q") (.int 1),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

def rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, q = 2, p = -5/4`, other scalars one, the source is
regular near one but the written divisor vanishes. -/
theorem rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.heads .real := by
  let r := rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "q" then 2 else if k = "p" then -5 / 4 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction] at hi
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hU : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 1 by fun_prop).eventually_mem
        (isOpen_Ioi.mem_nhds (by norm_num))
    have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 2 + v ^ 2 + v ^ 4 :=
      (show ContinuousAt (fun v : ℝ => 2 + v ^ 2 + v ^ 4) 1 by fun_prop).eventually_mem
        (isOpen_Ioi.mem_nhds (by norm_num))
    filter_upwards [hU, hQ] with v hU hQ
    real_defined [r, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hU, hQ, hU.ne', hQ.ne']
  · intro Φ
    real_defined [r, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, q = 2, p = -5/4`, other scalars one, the source is
regular near one but the written divisor vanishes. -/
theorem rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.heads .complex := by
  let r := rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "q" then 2 else if k = "p" then -5 / 4 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction] at hi
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · have hU : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hQ : ∀ᶠ v : ℂ in 𝓝 1, 2 + v ^ 2 + v ^ 4 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + v ^ 2 + v ^ 4) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hU, hQ] with v hU hQ
    complex_defined [r, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hU, hQ, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    complex_defined [r, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted, rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- Split the binomial without a total-degree divisor or a source-point exclusion. -/
def rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionAsPrinted with
    id := "integration.rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReduction"}
    (.left .factor (.pow (.app2 .add (binomial "a" "b" (.pow (.var "x") (.int 2))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) "d" "e" (.pow (.var "x") (.int 2)) (.var "q")

def rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The split covers the full written real source domain. -/
theorem rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting_holds_real :
    rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split covers the full written complex source domain. -/
theorem rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting_holds_complex :
    rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule060QuadraticBinomialPowerTimesQuarticTrinomialPowerReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The written result and residuals on the source domain, with the written selectors. -/
def rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction with
    id := "integration.rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:31"
    excluded := []
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .int (.var "q"),
      .gt (.var "q") (.int 1),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

def rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, q = 2, p = -5/4`, other scalars one, the source is
regular near one but the written divisor vanishes. -/
theorem rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.heads .real := by
  let r := rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "q" then 2 else if k = "p" then -5 / 4 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction] at hi
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hU : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) 1 by fun_prop).eventually_mem
        (isOpen_Ioi.mem_nhds (by norm_num))
    have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 2 + v ^ 4 :=
      (show ContinuousAt (fun v : ℝ => 2 + v ^ 4) 1 by fun_prop).eventually_mem
        (isOpen_Ioi.mem_nhds (by norm_num))
    filter_upwards [hU, hQ] with v hU hQ
    real_defined [r, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, hU, hQ, hU.ne', hQ.ne']
  · intro Φ
    real_defined [r, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, q = 2, p = -5/4`, other scalars one, the source is
regular near one but the written divisor vanishes. -/
theorem rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.heads .complex := by
  let r := rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "q" then 2 else if k = "p" then -5 / 4 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction] at hi
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · have hU : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hQ : ∀ᶠ v : ℂ in 𝓝 1, 2 + v ^ 4 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + v ^ 4) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hU, hQ] with v hU hQ
    complex_defined [r, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, hU, hQ, Complex.slitPlane_ne_zero hU, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    complex_defined [r, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted, rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- Split the binomial without a total-degree divisor or a source-point exclusion. -/
def rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionAsPrinted with
    id := "integration.rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReduction"}
    (.left .factor (.pow (binomial "a" "c" (.pow (.var "x") (.int 4))) (.var "p"))) "d" "e" (.pow (.var "x") (.int 2)) (.var "q")

def rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The split covers the full written real source domain. -/
theorem rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting_holds_real :
    rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split covers the full written complex source domain. -/
theorem rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting_holds_complex :
    rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule061QuadraticBinomialPowerTimesQuarticBinomialPowerReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

end OSR.Rubi
