module

public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules025To081
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules038To065OfQuadraticBinomialPower
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section

/-! # Written divisors and auxiliary coefficients of affine-quadratic reductions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open OSR.Toolkit.BinomialOrderSplitting

private theorem real_chart (b : ℝ) :
    ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + x ∧ 0 < 1 + b * x ^ 2 := by
  exact ((show ContinuousAt (fun x : ℝ => 1 + x) 0 by fun_prop).eventually_mem
    (Ioi_mem_nhds (by norm_num))).and
    ((show ContinuousAt (fun x : ℝ => 1 + b * x ^ 2) 0 by fun_prop).eventually_mem
      (Ioi_mem_nhds (by norm_num)))

private theorem complex_chart (b : ℂ) :
    ∀ᶠ x : ℂ in 𝓝 0, 1 + x ∈ Complex.slitPlane ∧ 1 + b * x ^ 2 ∈ Complex.slitPlane := by
  exact ((show ContinuousAt (fun x : ℂ => 1 + x) 0 by fun_prop).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds (by norm_num))).and
    ((show ContinuousAt (fun x : ℂ => 1 + b * x ^ 2) 0 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num)))

private theorem half_not_int (k : ℤ) : (1 / 2 : ℝ) ≠ k := by
  intro h
  have hk : (2 : ℝ) * (k : ℝ) = 1 := by linarith
  have : 2 * k = 1 := by exact_mod_cast hk
  omega

private theorem neg_three_halves_not_int (k : ℤ) : (-(3 / 2) : ℝ) ≠ k := by
  intro h
  have hk : (1 / 2 : ℝ) = (k : ℝ) + 2 := by linarith
  exact half_not_int (k + 2) (by simpa using hk)

private theorem complex_half_not_int (k : ℤ) : (1 / 2 : ℂ) ≠ k := by
  intro h
  exact half_not_int k (by simpa [Complex.div_re, Complex.normSq_apply] using congrArg Complex.re h)

private theorem complex_neg_three_halves_not_int (k : ℤ) : (-(3 / 2) : ℂ) ≠ k := by
  intro h
  exact neg_three_halves_not_int k (by simpa [Complex.div_re, Complex.normSq_apply] using congrArg Complex.re h)

/-- The written result and its translated source selectors. -/
def rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion with
    id := rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:22"
    offCutReal := []
    offCutComplex := []
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2)))) (.int (-1)))) (.var "I2")))
    integrals := [
      ("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n")))),
      ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.var "x"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
    conditions := [.nint (.var "m"),
      .nint (.var "n"),
      .gt (.var "m") (.int 0),
      .gt (.int (-1)) (.var "n"),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

/-- At zero the source is regular, but a written expression has no value. -/
theorem rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted
  let env : String → ℝ := fun k => if k = "m" then 1 / 2 else if k = "n" then -(3 / 2) else if k = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion, env, FieldInterpretation.real, intValue?_eq_some_iff, half_not_int, neg_three_halves_not_int, not_exists]
  · filter_upwards [real_chart (-1)] with x ⟨hA, hQ⟩
    real_defined [r, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion, env, hA, hQ, hA.ne', hQ.ne']
    exact Or.inl (by simpa only [neg_one_mul] using hQ.ne')
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion, env, HeadInterpretation.none]

/-- At zero the source is regular, but a written expression has no value. -/
theorem rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted
  let env : String → ℂ := fun k => if k = "m" then 1 / 2 else if k = "n" then -(3 / 2) else if k = "c" then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion, env, complex_half_not_int, complex_neg_three_halves_not_int, not_exists]
  · filter_upwards [complex_chart (-1)] with x ⟨hA, hQ⟩
    complex_defined [r, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion, env, hA, hQ, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ]
    exact Or.inl (by simpa only [neg_one_mul] using Complex.slitPlane_ne_zero hQ)
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted, rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansion, env, HeadInterpretation.none]

/-- Split one nonclosed order, with no new restriction. -/
def rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrinted
    (.left (.left .factor (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.pow (binomial "a" "c" (.pow (.var "x") (.int 2))) (.int (-1)))) "d" "e" (.var "x") (.var "m")

def rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule022TwoLinearPowersOverQuadraticBinomialExpansionAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The written result and its translated source selectors. -/
def rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:42"
    offCutReal := []
    offCutComplex := []
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g"))) (.pow (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int (-1)))) (.var "I1")))
    integrals := [
      ("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- At zero the source is regular, but a written expression has no value. -/
private theorem rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_fails_real (order : Bool) :
    ¬ rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun k => if k = "p" then (if order then -1 else -2) else if k = "m" then (if order then -1 else 1) else if k = "c" ∧ !order then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i; rfl
  · cases order <;> real_defined [r, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]
  · filter_upwards [real_chart ((if order then 1 else -1))] with x ⟨hA, hQ⟩
    cases order <;> real_defined [r, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, hA, hQ, hA.ne', hQ.ne']
    all_goals exact Or.inl (by simpa using hQ)
  · intro Φ
    cases order <;> real_defined [r, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, HeadInterpretation.none]

/-- The order divisor and the resultant can each vanish on a regular chart. -/
theorem rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real :=
  rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_fails_real true

/-- At zero the source is regular, but a written expression has no value. -/
private theorem rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_fails_complex (order : Bool) :
    ¬ rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun k => if k = "p" then (if order then -1 else -2) else if k = "m" then (if order then -1 else 1) else if k = "c" ∧ !order then -1 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i; rfl
  · cases order <;> complex_defined [r, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env]
  · filter_upwards [complex_chart ((if order then 1 else -1))] with x ⟨hA, hQ⟩
    cases order <;> complex_defined [r, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, hA, hQ, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ]
    all_goals exact Or.inl (by simpa using hQ)
  · intro Φ
    cases order <;> complex_defined [r, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, env, HeadInterpretation.none]

/-- The order divisor and the resultant can each vanish on a regular chart. -/
theorem rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex :=
  rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted_fails_complex true

/-- Split one nonclosed order, with no new restriction. -/
def rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrinted
    (.right (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) .factor) "a" "c" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule042LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The written result and its translated source selectors. -/
def rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:81"
    offCutReal := []
    offCutComplex := []
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "a") (.fn "f1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "f"), (.var "g"), (.var "n"), (.var "a"), (.var "c"), (.var "p")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "f"), (.var "g"), (.var "n"), (.var "a"), (.var "c"), (.var "p")]))) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
    integrals := [
      ("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int (-1)) (.var "m")))) (.app2 .mul (.app2 .add (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) (.app2 .mul (.int (-1)) (.app2 .add (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "f"), (.var "g"), (.var "n"), (.var "a"), (.var "c"), (.var "p")])) (.app2 .mul (.fn "f1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "f"), (.var "g"), (.var "n"), (.var "a"), (.var "c"), (.var "p")])) (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.fn "e1" (.args [(.var "d"), (.var "e"), (.var "m"), (.var "f"), (.var "g"), (.var "n"), (.var "a"), (.var "c"), (.var "p")]))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int (-1)) (.var "m")))))))]
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 1),
      .gt (.int (-1)) (.var "p"),
      .int (.var "m"),
      .gt (.int 0) (.var "m"),
      .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)] }

def rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads : List HeadSemantics := []

/-- At zero the source is regular, but a written expression has no value. -/
theorem rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads .real := by
  let r := rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun k => if k = "m" then -1 else if k = "n" then 2 else if k = "p" then -2 else if k = "f" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i; rfl
  · real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, r, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction, env]
  · have hF : ∀ᶠ x : ℝ in 𝓝 0, 0 < 2 + x :=
      (show ContinuousAt (fun x : ℝ => 2 + x) 0 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))
    filter_upwards [real_chart 1, hF] with x ⟨hA, hQ⟩ hF
    real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, r, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, hA, hQ, hF, hA.ne', hQ.ne']
    exact Or.inl (by simpa only [one_mul] using hQ)
  · intro Φ
    real_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, r, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, HeadInterpretation.none]

/-- At zero the source is regular, but a written expression has no value. -/
theorem rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads .complex := by
  let r := rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun k => if k = "m" then -1 else if k = "n" then 2 else if k = "p" then -2 else if k = "f" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i; rfl
  · complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, r, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction, env]
  · have hF : ∀ᶠ x : ℂ in 𝓝 0, 2 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 2 + x) 0 by fun_prop).eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [complex_chart 1, hF] with x ⟨hA, hQ⟩ hF
    complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, r, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, hA, hQ, hF, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ]
    exact Or.inl (by simpa only [one_mul] using hQ)
  · intro Φ
    complex_defined [FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, r, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReduction, env, HeadInterpretation.none]

/-- Split one nonclosed order, with no new restriction. -/
def rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrinted
    (.right (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "n"))) .factor) "a" "c" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule081TwoLinearPowersTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The written result and its translated source selectors. -/
def rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion with
    id := rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:103"
    offCutReal := []
    offCutComplex := []
    result := (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.var "I2"))))
    integrals := [
      ("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
      ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
    conditions := [.ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

/-- At zero the source is regular, but a written expression has no value. -/
theorem rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted
  let env : String → ℝ := fun k => 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion, env]
  · filter_upwards [real_chart (1)] with x ⟨hA, hQ⟩
    real_defined [r, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion, env, FieldInterpretation.real, intValue?_eq_some_iff, hA, hQ, hA.ne', hQ.ne', Real.sqrt_pos.2 hA, Real.sqrt_pos.2 hQ]
    exact ⟨by simpa using hQ.le, Or.inl (by simpa using (Real.sqrt_pos.2 hQ).ne')⟩
  · intro Φ
    real_defined [r, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion, env, HeadInterpretation.none]

/-- At zero the source is regular, but a written expression has no value. -/
theorem rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted
  let env : String → ℂ := fun k => 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion, env]
  · filter_upwards [complex_chart (1)] with x ⟨hA, hQ⟩
    complex_defined [r, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion, env, hA, hQ, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ, (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hA), (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hQ)]
    exact ⟨Or.inl (by simpa only [one_mul] using hQ), Or.inl (by simpa only [one_mul] using (complex_sqrt_eq_zero _).not.mpr (Complex.slitPlane_ne_zero hQ))⟩
  · intro Φ
    complex_defined [r, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansionAsPrinted, rubi01_01_02_09Rule103OneOverProductOfSqrtLinearAndLinearToThreeHalvesAndSqrtQuadraticBinomialExpansion, env, HeadInterpretation.none]

end OSR.Rubi
