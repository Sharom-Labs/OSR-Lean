module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
import OSR.Toolkit.WeightedDegreeReductions

@[expose] public section

/-!
# Refute the written reductions at zero weighted degree

The weighted order divisor is zero on these assignments. The source bases
are positive at one and stay regular on a neighborhood. In particular, this
is not an isolated ambiguity in the value of the integrand.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- The literal reduction with its written selectors, before the extra order guard. -/
def rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction with
    id := rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:39"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.var "q") (.int 0),
      .gt (.var "p") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

def rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = -3`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .real := by
  let r := rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "m" then -3 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 1] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = -3`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .complex := by
  let r := rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "m" then -3 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 1] with v ⟨h0, h1, h2⟩
    simp only [pow_one] at h1 h2
    complex_defined [r, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule036XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- The literal reduction with its written selectors, before the extra order guard. -/
def rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction with
    id := rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:40"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.var "q") (.int 1),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

def rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = -4, q = 2`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .real := by
  let r := rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "m" then -4 else if k = "q" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 1] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = -4, q = 2`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .complex := by
  let r := rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "m" then -4 else if k = "q" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 1] with v ⟨h0, h1, h2⟩
    simp only [pow_one] at h1 h2
    complex_defined [r, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule037XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- The literal reduction with its written selectors, before the extra order guard. -/
def rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction with
    id := rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:41"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.var "q") (.int 0),
      .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

def rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = 2, p = -4`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .real := by
  let r := rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "m" then 2 else if k = "p" then -4 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 1] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = 2, p = -4`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .complex := by
  let r := rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "m" then 2 else if k = "p" then -4 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 1] with v ⟨h0, h1, h2⟩
    simp only [pow_one] at h1 h2
    complex_defined [r, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule038XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- The literal reduction with its written selectors, before the extra order guard. -/
def rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction with
    id := rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:42"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.var "n"),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "q") (.int 0)] }

def rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = 3, p = -3, q = -1`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .real := by
  let r := rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "m" then 3 else if k = "p" then -3 else if k = "q" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 1] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = 3, p = -3, q = -1`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .complex := by
  let r := rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "m" then 3 else if k = "p" then -3 else if k = "q" then -1 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 1] with v ⟨h0, h1, h2⟩
    simp only [pow_one] at h1 h2
    complex_defined [r, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule039XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- The literal reduction with its written selectors, before the extra order guard. -/
def rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction with
    id := rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:60"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .gt (.var "q") (.int 0),
      .gt (.var "p") (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

def rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = -3`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .real := by
  let r := rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "m" then -3 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 1] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = -3`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .complex := by
  let r := rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "m" then -3 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 1] with v ⟨h0, h1, h2⟩
    simp only [pow_one] at h1 h2
    complex_defined [r, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule068XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

/-- The literal reduction with its written selectors, before the extra order guard. -/
def rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction with
    id := rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:61"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .gt (.var "q") (.int 1),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "p") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

def rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted.heads : List HeadSemantics := []

/-- At `a = 2, m = -4, q = 2`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_real :
    ¬ rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .real := by
  let r := rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted
  let env : String → ℝ := fun k => if k = "a" then 2 else if k = "m" then -4 else if k = "q" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone
  · intro i hi
    simp [r, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · real_defined [r, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_bases_near_one 1] with v ⟨h0, h1, h2⟩
    real_defined [r, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update,
      h0, h1, h2, h0.ne', h1.ne', h2.ne']
  · intro Φ
    real_defined [r, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- At `a = 2, m = -4, q = 2`, with the other scalars equal to one,
the source is regular near `x = 1` but the result divides by zero. -/
theorem rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted_not_holds_complex :
    ¬ rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted.heads .complex := by
  let r := rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted
  let env : String → ℂ := fun k => if k = "a" then 2 else if k = "m" then -4 else if k = "q" then 2 else 1
  intro h
  have hnone := h.2 HeadInterpretation.none (by simp [HeadInterpretation.Admits, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted.heads])
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 1 ?_ ?_ ?_ hnone.2.2
  · intro i hi
    simp [r, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction] at hi ⊢
    rcases hi with rfl
    all_goals rfl
  · complex_defined [r, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_bases_near_one 1] with v ⟨h0, h1, h2⟩
    simp only [pow_one] at h1 h2
    complex_defined [r, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
      h0, h1, h2, Complex.slitPlane_ne_zero h0, Complex.slitPlane_ne_zero h1, Complex.slitPlane_ne_zero h2]
  · intro Φ
    complex_defined [r, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReductionAsPrinted, rubi01_01_03_04Rule069XPowerTimesTwoBinomialPowersReduction, env, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]

end OSR.Rubi
