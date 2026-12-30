module

public import OSR.Rubi.Chapter01.Section01_01_03_06.ProofsRule016XPowerTimesTwoBinomialPowersTimesBinomialReduction
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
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
def rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction with
    id := rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:13"
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.var "q") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

def rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = -4`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.heads .real := by
  let r := rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "m" then -4 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 1] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = -4`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.heads .complex := by
  let r := rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "m" then -4 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 1] with v ⟨h0, h1, h2⟩
    simp only [pow_one] at h1 h2
    complex_defined [r, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- The literal reduction with its written selectors, before the extra order guard. -/
def rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReduction with
    id := rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:26"
    conditions := [.gt (.var "q") (.int 0),
      .ne (.var "g") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

def rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = -4`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.heads .real := by
  let r := rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "m" then -4 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 1] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = -4`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.heads .complex := by
  let r := rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "m" then -4 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 1] with v ⟨h0, h1, h2⟩
    simp only [pow_one] at h1 h2
    complex_defined [r, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted, rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]


open OSR.Toolkit.BinomialOrderSplitting

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted with
    id := rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction.id}
    (.left (.right (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.var "n"))) (.var "p"))) .factor) (binomial "e" "f" (.pow (.var "x") (.var "n")))) "c" "d" (.pow (.var "x") (.var "n")) (.var "q")

def rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- A reduction without the total-degree divisor, using the same source. -/
def rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrinted with
    id := rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReduction.id}
    (.left (.right (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.var "n"))) (.var "p"))) .factor) (binomial "e" "f" (.pow (.var "x") (.var "n")))) "c" "d" (.pow (.var "x") (.var "n")) (.var "q")

def rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The replacement requires no additional real condition. -/
theorem rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting_holds_real :
    rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The replacement requires no additional complex condition. -/
theorem rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting_holds_complex :
    rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule030XPowerTimesTwoBinomialPowersTimesBinomialReductionByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

/-- The written result and residuals on the source domain, with the written selectors. -/
def rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList : CalculusRule :=
  {rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate with
    id := "integration.rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:14"
    excluded := []
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
      .ne (.var "g") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "q") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "f") (.int 0)] }

def rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList.heads : List HeadSemantics := []

/-- At `a = 2, p = -1, q = -2`, other scalars one, the source is
regular near one but the written divisor vanishes. -/
theorem rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList_not_holds_real :
    ¬ rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList.heads .real := by
  let r := rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "p" then -1 else if k = "q" then -2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate] at hi
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 1] with v ⟨h0, h1, h2⟩
    simp only [pow_one] at h1 h2
    real_defined [r, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, p = -1, q = -2`, other scalars one, the source is
regular near one but the written divisor vanishes. -/
theorem rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList_not_holds_complex :
    ¬ rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList.heads .complex := by
  let r := rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "p" then -1 else if k = "q" then -2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate] at hi
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 1] with v ⟨h0, h1, h2⟩
    simp only [pow_one] at h1 h2
    complex_defined [r, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update, h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList, rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- Split the binomial without a total-degree divisor or a source-point exclusion. -/
def rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionInListByBinomialOrderSplitting : CalculusRule :=
  splitOrder {rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionAsPrintedInList with
    id := "integration.rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionInList"}
    (.left (.right (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (binomial "a" "b" (.pow (.var "x") (.var "n"))) (.var "p"))) .factor) (binomial "e" "f" (.pow (.var "x") (.var "n")))) "c" "d" (.pow (.var "x") (.var "n")) (.var "q")

def rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionInListByBinomialOrderSplitting.heads : List HeadSemantics := []

/-- The split covers the full written real source domain. -/
theorem rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionInListByBinomialOrderSplitting_holds_real :
    rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionInListByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionInListByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split covers the full written complex source domain. -/
theorem rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionInListByBinomialOrderSplitting_holds_complex :
    rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionInListByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionInListByBinomialOrderSplitting.heads .complex :=
  splitOrder_holds_complex ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide) (by decide)

end OSR.Rubi
