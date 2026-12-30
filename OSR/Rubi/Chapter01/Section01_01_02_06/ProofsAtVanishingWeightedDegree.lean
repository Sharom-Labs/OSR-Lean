module

public import OSR.Rubi.Chapter01.Section01_01_02_06.StatedRules001To020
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
def rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
    id := rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r:9"
    conditions := [.gt (.var "q") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

def rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = -7`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.heads .real := by
  let r := rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "n" then 2 else if k = "m" then -7 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 2] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = -7`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.heads .complex := by
  let r := rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "n" then 2 else if k = "m" then -7 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 2] with v ⟨h0, h1, h2⟩
    complex_defined [r, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- The literal reduction with its written selectors, before the extra order guard. -/
def rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted : CalculusRule :=
  {rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction with
    id := rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.6 (g x)^m (a+b x^2)^p (c+d x^2)^q (e+f x^2)^r.m:10"
    conditions := [.gt (.var "m") (.int 1),
      .ne (.var "g") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "q") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

def rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = 3, p = -4`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.heads .real := by
  let r := rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "n" then 2 else if k = "m" then 3 else if k = "p" then -4 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 2] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = 3, p = -4`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.heads .complex := by
  let r := rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "n" then 2 else if k = "m" then 3 else if k = "p" then -4 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 2] with v ⟨h0, h1, h2⟩
    complex_defined [r, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted, rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]


open OSR.Toolkit.BinomialOrderSplitting

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted with
    id := rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.id}
    (.left (.right (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.int 2))) (.var "p"))) .factor) (binomial "e" "f" (.pow (.var "x") (.int 2)))) "c" "d" (.pow (.var "x") (.int 2)) (.var "q")

def rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_06Rule009XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionAsPrinted with
    id := rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReduction.id}
    (.left (.right (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.int 2))) (.var "p"))) .factor) (binomial "e" "f" (.pow (.var "x") (.int 2)))) "c" "d" (.pow (.var "x") (.int 2)) (.var "q")

def rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_06Rule010XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

end OSR.Rubi
