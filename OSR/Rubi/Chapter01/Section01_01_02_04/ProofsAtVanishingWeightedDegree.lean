module

public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules028To067
public import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-!
# Refute the written reductions at zero weighted degree

The weighted order divisor is zero on these assignments. The source bases
are positive at one and stay regular on a neighborhood. In particular, this
is not an isolated ambiguity in the value of the integrand. The replacements
lower one binomial order by splitting it without a total-degree divisor.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The literal reduction with its written selectors, before the extra order guard. -/
def rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction with
    id := rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:62"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .gt (.var "q") (.int 0),
      .gt (.var "p") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

def rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = -5`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads .real := by
  let r := rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "n" then 2 else if k = "m" then -5 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 2] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = -5`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads .complex := by
  let r := rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "n" then 2 else if k = "m" then -5 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 2] with v ⟨h0, h1, h2⟩
    complex_defined [r, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- The literal reduction with its written selectors, before the extra order guard. -/
def rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction with
    id := rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:63"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .gt (.var "q") (.int 1),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

def rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = -7, q = 2`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads .real := by
  let r := rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "n" then 2 else if k = "m" then -7 else if k = "q" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 2] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = -7, q = 2`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads .complex := by
  let r := rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "n" then 2 else if k = "m" then -7 else if k = "q" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 2] with v ⟨h0, h1, h2⟩
    complex_defined [r, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- The literal reduction with its written selectors, before the extra order guard. -/
def rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction with
    id := rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:64"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .gt (.var "q") (.int 0),
      .gt (.var "m") (.int 1),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

def rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = 3, p = -3`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads .real := by
  let r := rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "n" then 2 else if k = "m" then 3 else if k = "p" then -3 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 2] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = 3, p = -3`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads .complex := by
  let r := rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "n" then 2 else if k = "m" then 3 else if k = "p" then -3 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 2] with v ⟨h0, h1, h2⟩
    complex_defined [r, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- The literal reduction with its written selectors, before the extra order guard. -/
def rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction with
    id := rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:65"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .gt (.var "m") (.int 3),
      .ne (.var "e") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "q") (.int 0)] }

def rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = 7, p = -3, q = -1`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads .real := by
  let r := rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "n" then 2 else if k = "m" then 7 else if k = "p" then -3 else if k = "q" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 2] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = 7, p = -3, q = -1`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads .complex := by
  let r := rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "n" then 2 else if k = "m" then 7 else if k = "p" then -3 else if k = "q" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 2] with v ⟨h0, h1, h2⟩
    complex_defined [r, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted, rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]


open OSR.Toolkit.BinomialOrderSplitting

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted with
    id := rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReduction.id}
    (.right (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.int 2))) (.var "p"))) .factor) "c" "d" (.pow (.var "x") (.int 2)) (.var "q")

def rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule044XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted with
    id := rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReduction.id}
    (.right (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.int 2))) (.var "p"))) .factor) "c" "d" (.pow (.var "x") (.int 2)) (.var "q")

def rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule045XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted with
    id := rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReduction.id}
    (.right (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.int 2))) (.var "p"))) .factor) "c" "d" (.pow (.var "x") (.int 2)) (.var "q")

def rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule046XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionAsPrinted with
    id := rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReduction.id}
    (.right (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.int 2))) (.var "p"))) .factor) "c" "d" (.pow (.var "x") (.int 2)) (.var "q")

def rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule047XPowerTimesTwoQuadraticBinomialPowersReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

end OSR.Rubi
