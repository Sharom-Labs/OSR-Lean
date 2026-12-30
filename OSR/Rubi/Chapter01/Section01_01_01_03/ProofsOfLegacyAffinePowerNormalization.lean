module

public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsOfAffinePowersBySlopeMagnitude
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Earlier affine power normalizations with positive scales

The v4.16 rewritings have the same mathematical source and written formulas
as the corresponding release rules. Keep the v4.16 identifiers and provenance.
The witnesses use integer part zero for the order `1/2`; they do not depend on
a singular source point.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem affine_real (c t : ℝ) (h : 0 < c + t) :
    ∀ᶠ v in 𝓝 t, 0 < c + v :=
  (show ContinuousAt (fun v : ℝ => c + v) t by fun_prop).eventually (lt_mem_nhds h)

private theorem half_not_int : ∀ k : ℤ, ¬ (1 / 2 : ℝ) = k := by
  intro k hk
  have he : (2 * k : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℝ) * (k : ℝ) = 1 by linear_combination -2 * hk)
  omega

/-- The written v4.16 normalization with its algebraic selectors. -/
def rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting with
    id := rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:65"
    offCutReal := []
    offCutComplex := []
    conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .int (.var "p"),
    .ge (.int 0) (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0),
    .int (.fn "k" (.args [(.var "n")]))] }

def rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At a = 2 and m = n = 1/2 with the remaining coefficients and p = 1, the source is regular near x = 0 but the result takes a half-power of −(1+x). -/
theorem rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrinted.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrinted.heads := by simp [rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrinted.heads, HeadInterpretation.Admits]
  let r := rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrinted
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "m" then (1/2) else if s = "n" then (1/2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro j hj
    simp [r, rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting] at hj
    subst j
    rfl
  · real_defined [r, rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int]
  · filter_upwards [affine_real 1 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 2 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0 h1
    real_defined [r, rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, h0, h1, h0.ne', h1.ne', real_root_ne_zero h0, real_root_ne_zero h1]
  · intro Φ
    real_defined [r, rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, List.head!]

/-- Divide the selected affine by the positive magnitude of its slope. -/
def rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrinted with
    id := rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewriting.id ++ "AsPrintedBySlopeMagnitude"
    result := rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.result
    integrals := rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.integrals
    conditions := rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.conditions }

def rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule065ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads .real :=
  rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude_holds_real

/-- The written v4.16 normalization with its algebraic selectors. -/
def rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting with
    id := rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:67"
    offCutReal := []
    offCutComplex := []
    conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .nint (.var "p"),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .ge (.int 0) (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .int (.fn "k" (.args [(.var "p")]))] }

def rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At a = 2, c = 3, and m = n = p = 1/2 with other coefficients 1, the source is regular near x = 0 but the result takes a half-power of −(1+x). -/
theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrinted.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrinted.heads := by simp [rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrinted.heads, HeadInterpretation.Admits]
  let r := rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrinted
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "m" then (1/2) else if s = "n" then (1/2) else if s = "p" then (1/2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro j hj
    simp [r, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting] at hj
    subst j
    rfl
  · real_defined [r, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int]
  · filter_upwards [affine_real 1 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 2 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 3 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0 h1 h2
    real_defined [r, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, h0, h1, h2, h0.ne', h1.ne', h2.ne', real_root_ne_zero h0, real_root_ne_zero h1, real_root_ne_zero h2]
  · intro Φ
    real_defined [r, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, List.head!]

/-- Divide the selected affine by the positive magnitude of its slope. -/
def rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrinted with
    id := rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewriting.id ++ "AsPrintedBySlopeMagnitude"
    result := rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.result
    integrals := rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.integrals
    conditions := rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.conditions }

def rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule067ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads .real :=
  rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude_holds_real

/-- The written v4.16 normalization with its algebraic selectors. -/
def rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting with
    id := rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:68"
    offCutReal := []
    offCutComplex := []
    conditions := [.nint (.var "m"),
    .nint (.var "n"),
    .nint (.var "p"),
    .ge (.int 0) (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .int (.fn "k" (.args [(.var "n")]))] }

def rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At a = 2, and m = n = p = 1/2 with other coefficients 1, the source is regular near x = 0 but the result takes a half-power of −(1+x). -/
theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrinted.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrinted.heads := by simp [rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrinted.heads, HeadInterpretation.Admits]
  let r := rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrinted
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "m" then (1/2) else if s = "n" then (1/2) else if s = "p" then (1/2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro j hj
    simp [r, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting] at hj
    subst j
    rfl
  · real_defined [r, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int]
  · filter_upwards [affine_real 1 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 2 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0 h1
    real_defined [r, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, h0, h1, h0.ne', h1.ne', real_root_ne_zero h0, real_root_ne_zero h1]
  · intro Φ
    real_defined [r, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, List.head!]

/-- Divide the selected affine by the positive magnitude of its slope. -/
def rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrinted with
    id := rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewriting.id ++ "AsPrintedBySlopeMagnitude"
    result := rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.result
    integrals := rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.integrals
    conditions := rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.conditions }

def rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads : List HeadSemantics := []

theorem rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude_holds_real :
    rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule068ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude.heads .real :=
  rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrintedBySlopeMagnitude_holds_real

end OSR.Rubi
