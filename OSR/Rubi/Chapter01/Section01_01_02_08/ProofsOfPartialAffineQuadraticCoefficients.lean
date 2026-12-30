module

public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules017To089
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-! # Partial coefficients in affine-quadratic order reductions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open OSR.Toolkit.BinomialOrderSplitting

private theorem real_chart :
    ∀ᶠ x : ℝ in 𝓝 1, 0 < x ∧ 0 < 2 + x ∧ 0 < 1 + x ^ 2 := by
  have h : ∀ᶠ x : ℝ in 𝓝 1, 0 < x := Ioi_mem_nhds one_pos
  exact h.and <|
    ((show ContinuousAt (fun x : ℝ => 2 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))).and
    ((show ContinuousAt (fun x : ℝ => 1 + x ^ 2) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num)))

private theorem complex_chart :
    ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane ∧ 2 + x ∈ Complex.slitPlane ∧ 1 + x ^ 2 ∈ Complex.slitPlane := by
  have h : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
  exact h.and <|
    ((show ContinuousAt (fun x : ℂ => 2 + x) 1 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))).and
    ((show ContinuousAt (fun x : ℂ => 1 + x ^ 2) 1 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])))

/-- Release #17 with the written selectors, without assuming the auxiliary coefficients exist. -/
def rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:17"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.fn "f" (.args [(.var "m"), (.var "c"), (.var "d"), (.var "n"), (.var "a"), (.var "b"), (.var "p")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "e" (.args [(.var "m"), (.var "c"), (.var "d"), (.var "n"), (.var "a"), (.var "b"), (.var "p")]))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .mul (.int (-1)) (.app2 .add (.fn "e" (.args [(.var "m"), (.var "c"), (.var "d"), (.var "n"), (.var "a"), (.var "b"), (.var "p")])) (.app2 .mul (.fn "f" (.args [(.var "m"), (.var "c"), (.var "d"), (.var "n"), (.var "a"), (.var "b"), (.var "p")])) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.fn "e" (.args [(.var "m"), (.var "c"), (.var "d"), (.var "n"), (.var "a"), (.var "b"), (.var "p")])) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.pow (.pow (.var "x") (.var "m")) (.int (-1)))))))]
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 0),
      .int (.var "m"),
      .gt (.int 0) (.var "m"),
      .gt (.int (-1)) (.var "p"),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

def rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads : List HeadSemantics := []

/-- At x=1, take a=b=d=1, c=2, m=-1, n=1, p=-2. The source is regular but at least one translated coefficient has no value. -/
theorem rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads .real := by
  let r := rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun k => if k = "m" then -1 else if k = "n" then 1 else if k = "p" then -2 else if k = "c" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i; rfl
  · real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, r, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, intValue?_eq_some_iff]
  · filter_upwards [real_chart] with x ⟨hx, hA, hQ⟩
    real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, r, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, Function.update, hx, hA, hQ, hx.ne', hA.ne', hQ.ne']
  · intro Φ
    real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, r, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, HeadInterpretation.none]

/-- At x=1, take a=b=d=1, c=2, m=-1, n=1, p=-2. The source is regular but at least one translated coefficient has no value. -/
theorem rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads .complex := by
  let r := rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun k => if k = "m" then -1 else if k = "n" then 1 else if k = "p" then -2 else if k = "c" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i; rfl
  · complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, r, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, intValue?_eq_some_iff]
  · filter_upwards [complex_chart] with x ⟨hx, hA, hQ⟩
    complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, r, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, Function.update, hx, hA, hQ, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, r, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, HeadInterpretation.none]

/-- Split the quadratic order instead of evaluating partial coefficients. -/
def rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
    (.right (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (binomial "c" "d" (.var "x")) (.var "n"))) .factor)
    "a" "b" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule017XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- Release #89 with the written selectors, without assuming the auxiliary coefficients exist. -/
def rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:89"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.fn "f" (.args [(.var "m"), (.var "c"), (.var "d"), (.var "n"), (.var "a"), (.var "b"), (.var "p")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.fn "e" (.args [(.var "m"), (.var "c"), (.var "d"), (.var "n"), (.var "a"), (.var "b"), (.var "p")]))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int (-1)) (.var "n")))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.app2 .mul (.int (-1)) (.app2 .add (.fn "e" (.args [(.var "m"), (.var "c"), (.var "d"), (.var "n"), (.var "a"), (.var "b"), (.var "p")])) (.app2 .mul (.fn "f" (.args [(.var "m"), (.var "c"), (.var "d"), (.var "n"), (.var "a"), (.var "b"), (.var "p")])) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.fn "e" (.args [(.var "m"), (.var "c"), (.var "d"), (.var "n"), (.var "a"), (.var "b"), (.var "p")])) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int (-1)) (.var "n")))))))]
    conditions := [.int (.var "m"),
      .gt (.var "m") (.int 1),
      .gt (.int (-1)) (.var "p"),
      .int (.var "n"),
      .gt (.int 0) (.var "n"),
      .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

def rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads : List HeadSemantics := []

/-- At x=1, take a=b=d=1, c=2, m=2, n=-1, p=-2. The source is regular but at least one translated coefficient has no value. -/
theorem rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads .real := by
  let r := rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun k => if k = "m" then 2 else if k = "n" then -1 else if k = "p" then -2 else if k = "c" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i; rfl
  · real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, r, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, intValue?_eq_some_iff]
  · filter_upwards [real_chart] with x ⟨hx, hA, hQ⟩
    real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, r, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, Function.update, hx, hA, hQ, hx.ne', hA.ne', hQ.ne']
  · intro Φ
    real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, r, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, HeadInterpretation.none]

/-- At x=1, take a=b=d=1, c=2, m=2, n=-1, p=-2. The source is regular but at least one translated coefficient has no value. -/
theorem rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads .complex := by
  let r := rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun k => if k = "m" then 2 else if k = "n" then -1 else if k = "p" then -2 else if k = "c" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i; rfl
  · complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, r, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, intValue?_eq_some_iff]
  · filter_upwards [complex_chart] with x ⟨hx, hA, hQ⟩
    complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, r, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, Function.update, hx, hA, hQ, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, r, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, HeadInterpretation.none]

/-- Split the quadratic order instead of evaluating partial coefficients. -/
def rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
    (.right (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (binomial "c" "d" (.var "x")) (.var "n"))) .factor)
    "a" "b" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule089XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

end OSR.Rubi
