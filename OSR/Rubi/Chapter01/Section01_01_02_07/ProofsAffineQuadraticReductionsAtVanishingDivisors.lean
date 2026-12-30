module

public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules017To037WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-! # Affine-quadratic recurrences at a written zero divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open OSR.Toolkit.BinomialOrderSplitting

private theorem real_chart (c : ℝ) (hc : 0 < c) :
    ∀ᶠ x : ℝ in 𝓝 0, 0 < c + c * x ∧ 0 < 1 + -1 * x ^ 2 := by
  exact ((show ContinuousAt (fun x : ℝ => c + c * x) 0 by fun_prop).eventually_mem
    (Ioi_mem_nhds (by simpa using hc))).and
    ((show ContinuousAt (fun x : ℝ => 1 + -1 * x ^ 2) 0 by fun_prop).eventually_mem
      (Ioi_mem_nhds (by norm_num)))

private theorem complex_chart (c : ℂ) (hc : c ∈ Complex.slitPlane) :
    ∀ᶠ x : ℂ in 𝓝 0, c + c * x ∈ Complex.slitPlane ∧ 1 + -1 * x ^ 2 ∈ Complex.slitPlane := by
  exact ((show ContinuousAt (fun x : ℂ => c + c * x) 0 by fun_prop).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds (by simpa using hc))).and
    ((show ContinuousAt (fun x : ℂ => 1 + -1 * x ^ 2) 0 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num)))

/-- The written result and source selectors. -/
def rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:9"
    offCutReal := []
    offCutComplex := []
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "n") (.var "p"))) (.pow (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int (-1)))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
      .int (.app2 .add (.var "n") (.var "p")),
      .gt (.app2 .add (.var "n") (.var "p")) (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0)] }

/-- At zero, both original factors are regular but the written prefactor has no value. -/
theorem rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun k => if k = "b" then -1 else if k = "p" then -2 else if k = "n" then 3 else if k = "c" ∨ k = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReduction, env]
  · filter_upwards [real_chart 2 (by norm_num [Complex.mem_slitPlane_iff])] with x ⟨hA, hQ⟩
    real_defined [r, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReduction, env, hA, hQ, hA.ne', hQ.ne']
    exact Or.inl (by simpa using hQ)
  · intro Φ
    real_defined [r, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReduction, env]

/-- At zero, both original factors are regular but the written prefactor has no value. -/
theorem rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun k => if k = "b" then -1 else if k = "p" then -2 else if k = "n" then 3 else if k = "c" ∨ k = "d" then 2 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReduction, env]
  · filter_upwards [complex_chart 2 (by norm_num [Complex.mem_slitPlane_iff])] with x ⟨hA, hQ⟩
    complex_defined [r, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReduction, env, hA, hQ, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ]
    exact Or.inl (by simpa only [neg_one_mul] using hQ)
  · intro Φ
    complex_defined [r, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReduction, env]

/-- Split the quadratic factor without solving for the source via the total degree or resultant. -/
def rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
    (.right (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) .factor)
    "a" "b" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The written result and source selectors. -/
def rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:36"
    offCutReal := []
    offCutComplex := []
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "b")) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "n") (.int 1)) (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))))) (.int (-1)))) (.var "I1"))))
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))))]
    conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
      .gt (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

/-- At zero, both original factors are regular but the written prefactor has no value. -/
theorem rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℝ := fun k => if k = "b" then -1 else if k = "n" then -4 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i
    rfl
  · real_defined [r, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReduction, env]
  · filter_upwards [real_chart 1 (by norm_num [Complex.mem_slitPlane_iff])] with x ⟨hA, hQ⟩
    real_defined [r, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReduction, env, hA, hQ, hA.ne', hQ.ne']
    exact ⟨Or.inl (by simpa only [one_mul] using hA), Or.inl (by simpa using hQ)⟩
  · intro Φ
    real_defined [r, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReduction, env]

/-- At zero, both original factors are regular but the written prefactor has no value. -/
theorem rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted.HoldsForAllExponents .complex := by
  let r := rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
  let env : String → ℂ := fun k => if k = "b" then -1 else if k = "n" then -4 else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_
  · intro i hi
    simp [r, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted] at hi
    subst i
    rfl
  · complex_defined [r, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReduction, env]
  · filter_upwards [complex_chart 1 (by norm_num [Complex.mem_slitPlane_iff])] with x ⟨hA, hQ⟩
    complex_defined [r, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReduction, env, hA, hQ, Complex.slitPlane_ne_zero hA, Complex.slitPlane_ne_zero hQ]
    exact ⟨Or.inl (by simpa only [one_mul] using hA), Or.inl (by simpa only [neg_one_mul] using hQ)⟩
  · intro Φ
    complex_defined [r, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted, rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReduction, env]

/-- Split the quadratic factor without solving for the source via the total degree or resultant. -/
def rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrinted
    (.right (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) .factor)
    "a" "b" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

theorem rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule036LinearPowerTimesQuadraticBinomialPowerReductionAsPrintedByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

end OSR.Rubi
