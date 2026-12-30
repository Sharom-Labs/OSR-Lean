module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules007To080AndUnreleasedRules071To073AndVersion4_16Rules007To068
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-!
# Undefined scales in the written affine normalizations

A normalized residual can be undefined even where all the source factors
are positive. The witnesses keep the selector tests of the release rule.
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

/-- The released normalization on its written parameter range. -/
def rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule077ThreeLinearPowersRewriting with
    id := rubi01_01_01_03Rule077ThreeLinearPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:77"
    offCutComplex := []
    conditions := [.int (.fn "k" (.args [(.var "n")])),
    .nint (.var "m"),
    .nint (.var "n"),
    .int (.var "p"),
    .ge (.int 0) (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "p") (.int 0)] }

def rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 0`, the source is regular but the written prefactor is undefined. -/
theorem rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted.heads := by simp [rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted.heads, HeadInterpretation.Admits]
  let r := rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "m" then (1/2) else if s = "n" then (1/2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro j hj
    simp [r, rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule077ThreeLinearPowersRewriting] at hj
    subst j
    rfl
  · real_defined [r, rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule077ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int]
  · filter_upwards [affine_real 1 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 2 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0 h1
    real_defined [r, rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule077ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, h0, h1, h0.ne', h1.ne', real_root_ne_zero h0, real_root_ne_zero h1]
  · intro Φ
    real_defined [r, rubi01_01_01_03Rule077ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule077ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, List.head!]

/-- The released normalization on its written parameter range. -/
def rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule079ThreeLinearPowersRewriting with
    id := rubi01_01_01_03Rule079ThreeLinearPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:79"
    offCutComplex := []
    conditions := [.int (.fn "k" (.args [(.var "p")])),
    .nint (.var "m"),
    .nint (.var "n"),
    .nint (.var "p"),
    .gt (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))) (.int 0),
    .ge (.int 0) (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)] }

def rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 0`, the source is regular but the written prefactor is undefined. -/
theorem rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted.heads := by simp [rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted.heads, HeadInterpretation.Admits]
  let r := rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "c" then 3 else if s = "m" then (1/2) else if s = "n" then (1/2) else if s = "p" then (1/2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro j hj
    simp [r, rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule079ThreeLinearPowersRewriting] at hj
    subst j
    rfl
  · real_defined [r, rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule079ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int]
  · filter_upwards [affine_real 1 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 2 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 3 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0 h1 h2
    real_defined [r, rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule079ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, h0, h1, h2, h0.ne', h1.ne', h2.ne', real_root_ne_zero h0, real_root_ne_zero h1, real_root_ne_zero h2]
  · intro Φ
    real_defined [r, rubi01_01_01_03Rule079ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule079ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, List.head!]

/-- The released normalization on its written parameter range. -/
def rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted : CalculusRule :=
  {rubi01_01_01_03Rule080ThreeLinearPowersRewriting with
    id := rubi01_01_01_03Rule080ThreeLinearPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:80"
    offCutComplex := []
    conditions := [.int (.fn "k" (.args [(.var "n")])),
    .nint (.var "m"),
    .nint (.var "n"),
    .nint (.var "p"),
    .ge (.int 0) (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)] }

def rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- At `x = 0`, the source is regular but the written prefactor is undefined. -/
theorem rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted.heads := by simp [rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted.heads, HeadInterpretation.Admits]
  let r := rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted
  let env : String → ℝ := fun s => if s = "a" then 2 else if s = "m" then (1/2) else if s = "n" then (1/2) else if s = "p" then (1/2) else 1
  refine not_holdsOnDomain_of_reduction_result_undefined (r := r) rfl ?_ env 0 ?_ ?_ ?_ (h.2 E hE)
  · intro j hj
    simp [r, rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule080ThreeLinearPowersRewriting] at hj
    subst j
    rfl
  · real_defined [r, rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule080ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int]
  · filter_upwards [affine_real 1 0 (by norm_num [Complex.mem_slitPlane_iff]), affine_real 2 0 (by norm_num [Complex.mem_slitPlane_iff])] with v h0 h1
    real_defined [r, rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule080ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, h0, h1, h0.ne', h1.ne', real_root_ne_zero h0, real_root_ne_zero h1]
  · intro Φ
    real_defined [r, rubi01_01_01_03Rule080ThreeLinearPowersRewritingAsPrinted, rubi01_01_01_03Rule080ThreeLinearPowersRewriting, env, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, E, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts, List.Forall₂, PowerExtension.realWithHeads, half_not_int, List.head!]

end OSR.Rubi
