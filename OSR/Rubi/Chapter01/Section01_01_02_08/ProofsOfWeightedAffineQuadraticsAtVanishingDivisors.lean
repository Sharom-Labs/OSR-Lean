module

public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-! # Written divisors of weighted affine and quadratic powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open OSR.Toolkit.BinomialOrderSplitting

private theorem real_chart :
    ∀ᶠ x : ℝ in 𝓝 1, 0 < x ∧ 0 < 2 + x ∧ 0 < 4 - x ^ 2 := by
  have h : ∀ᶠ x : ℝ in 𝓝 1, 0 < x := Ioi_mem_nhds one_pos
  exact h.and <|
    ((show ContinuousAt (fun x : ℝ => 2 + x) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num))).and
    ((show ContinuousAt (fun x : ℝ => 4 - x ^ 2) 1 by fun_prop).eventually_mem (Ioi_mem_nhds (by norm_num)))

private theorem complex_chart :
    ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane ∧ 2 + x ∈ Complex.slitPlane ∧ 4 - x ^ 2 ∈ Complex.slitPlane := by
  have h : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
  exact h.and <|
    ((show ContinuousAt (fun x : ℂ => 2 + x) 1 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))).and
    ((show ContinuousAt (fun x : ℂ => 4 - x ^ 2) 1 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])))

private theorem half_not_int_real : ¬ ∃ k : ℤ, (1 / 2 : ℝ) = k := by
  rintro ⟨k, hk⟩
  have h : (2 : ℝ) * k = 1 := by linarith
  have h' : 2 * k = (1 : ℤ) := by exact_mod_cast h
  omega

private theorem neg_three_halves_not_int_real : ¬ ∃ k : ℤ, (-(3 / 2) : ℝ) = k := by
  rintro ⟨k, hk⟩
  have h : (2 : ℝ) * k = -3 := by linarith
  have h' : 2 * k = (-3 : ℤ) := by exact_mod_cast h
  omega

private theorem half_not_int_complex : ¬ ∃ k : ℤ, (1 / 2 : ℂ) = k := by
  rintro ⟨k, hk⟩
  exact half_not_int_real ⟨k, by simpa [Complex.div_re, Complex.normSq_apply] using congrArg Complex.re hk⟩

private theorem neg_three_halves_not_int_complex : ¬ ∃ k : ℤ, (-(3 / 2) : ℂ) = k := by
  rintro ⟨k, hk⟩
  exact neg_three_halves_not_int_real ⟨k, by simpa [Complex.div_re, Complex.normSq_apply] using congrArg Complex.re hk⟩

/-- At x=1 with a=4, b=-1, c=2, d=1 and m=2, n=p=-1, e=1, the source is regular but the order divisor n+p+2 is zero. -/
theorem rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_not_holds_real :
    ¬ rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := by
  let r := rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction
  let env : String → ℝ := fun k => if k = "a" then 4 else if k = "b" then -1 else if k = "c" then 2 else if k = "n" ∨ k = "p" then -1 else if k = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [real_chart] with x ⟨hx, hA, hQ⟩
    real_defined [r, rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, Function.update, ← sub_eq_add_neg, hx, hA, hQ, hx.ne', hA.ne', hQ.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env]

/-- At x=1 with a=4, b=-1, c=2, d=1 and m=2, n=p=-1, e=1, the source is regular but the order divisor n+p+2 is zero. -/
theorem rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_not_holds_complex :
    ¬ rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction
  let env : String → ℂ := fun k => if k = "a" then 4 else if k = "b" then -1 else if k = "c" then 2 else if k = "n" ∨ k = "p" then -1 else if k = "m" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.complex, intValue?_eq_some_iff]
  · filter_upwards [complex_chart] with x ⟨hx, hA, hQ⟩
    complex_defined [r, rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, Function.update, ← sub_eq_add_neg, hx, hA, hQ, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    complex_defined [r, rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, env]

/-- A two-integral order split with no new divisor on the source chart. -/
def rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction (.left (.right (.pow (.app2 .mul (.var "e") (.var "x")) (.var "n")) .factor) (.pow (binomial "a" "b" (.pow (.var "x") (.int 2))) (.var "p"))) "c" "d" (.var "x") (.var "m")

def rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule060XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- Release #77 with its written order tests, before the added resultant condition. -/
def rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m:77"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.app2 .add (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "p"))) (.int 1))))) (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.var "n") (.int 2))) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))))) (.int (-1)))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.var "c") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))))) (.var "x")))))]
    conditions := [.gt (.var "p") (.int 0),
      .gt (.int (-2)) (.var "n"),
      .gt (.int 0) (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))),
      .or (.nint (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.ge (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

/-- At x=1 with a=4, b=-1, c=2, d=1 and n=-3, p=1, the source is regular but the resultant bc²+ad² is zero. -/
theorem rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 4 else if k = "b" then -1 else if k = "c" then 2 else if k = "n" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · real_defined [r, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [real_chart] with x ⟨hx, hA, hQ⟩
    real_defined [r, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, Function.update, ← sub_eq_add_neg, hx, hA, hQ, hx.ne', hA.ne', hQ.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env]

/-- At x=1 with a=4, b=-1, c=2, d=1 and n=-3, p=1, the source is regular but the resultant bc²+ad² is zero. -/
theorem rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 4 else if k = "b" then -1 else if k = "c" then 2 else if k = "n" then -3 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction] at hi
    subst i; rfl
  · complex_defined [r, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, FieldInterpretation.complex, intValue?_eq_some_iff]
  · filter_upwards [complex_chart] with x ⟨hx, hA, hQ⟩
    complex_defined [r, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env, Function.update, ← sub_eq_add_neg, hx, hA, hQ, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    complex_defined [r, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction, env]

/-- A two-integral order split with no new divisor on the source chart. -/
def rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrinted (.right (.app2 .mul (.var "x") (.pow (binomial "c" "d" (.var "x")) (.var "n"))) .factor) "a" "b" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- At x=1 with a=4, b=-1, c=2, d=1 and m=1/2, n=-3/2, e=1, the source is regular but the resultant bc²+ad² is zero. -/
theorem rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion_not_holds_real :
    ¬ rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := by
  let r := rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion
  let env : String → ℝ := fun k => if k = "a" then 4 else if k = "b" then -1 else if k = "c" then 2 else if k = "n" then -3 / 2 else if k = "m" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · real_defined [r, rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion, env, FieldInterpretation.real, intValue?_eq_some_iff, half_not_int_real, neg_three_halves_not_int_real]
  · filter_upwards [real_chart] with x ⟨hx, hA, hQ⟩
    real_defined [r, rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion, env, Function.update, ← sub_eq_add_neg, hx, hA, hQ, hx.ne', hA.ne', hQ.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion, env]

/-- At x=1 with a=4, b=-1, c=2, d=1 and m=1/2, n=-3/2, e=1, the source is regular but the resultant bc²+ad² is zero. -/
theorem rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion_not_holds_complex :
    ¬ rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion
  let env : String → ℂ := fun k => if k = "a" then 4 else if k = "b" then -1 else if k = "c" then 2 else if k = "n" then -3 / 2 else if k = "m" then 1 / 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · complex_defined [r, rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion, env, FieldInterpretation.complex, intValue?_eq_some_iff, half_not_int_complex, neg_three_halves_not_int_complex]
  · filter_upwards [complex_chart] with x ⟨hx, hA, hQ⟩
    complex_defined [r, rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion, env, Function.update, ← sub_eq_add_neg, hx, hA, hQ, Complex.slitPlane_ne_zero hx, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ]
  · intro Φ
    complex_defined [r, rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion, env]

/-- A two-integral order split with no new divisor on the source chart. -/
def rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansion (.left (.right (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) .factor) (.pow (binomial "a" "b" (.pow (.var "x") (.int 2))) (.int (-1)))) "c" "d" (.var "x") (.var "n")

def rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionByBinomialOrderSplitting_holds_real :
    rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

end OSR.Rubi
