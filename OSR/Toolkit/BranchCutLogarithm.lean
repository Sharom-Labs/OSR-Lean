module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.WithExt

@[expose] public section

/-!
# Logarithms off their branch cuts

Over ℂ, `ln(z)` has a value for `z ≠ 0`, and no derivative on the cut `(-∞, 0)`.  A proof that
differentiates it wherever it is defined therefore covers ℝ only.  (`arctan(z)` has no value on its
branch cuts, so it has a derivative wherever it has a value.)

`offLog I` is the complex interpretation in which it is defined only off its cut.  Such a
proof covers it too, and `reductionHoldsForAllExponents_awayFromBranchCuts` carries the result back: a rule holds off the
cuts if it holds in `offLog`, and `CalculusRule.offCutComplex` lists `z` for every `ln(z)` in the
integrand (`Listed`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The complex interpretation, with `ln` defined only off its branch cut. -/
noncomputable def complexAwayFromLogCut (E : HeadInterpretation ℂ) : FieldInterpretation ℂ :=
  { FieldInterpretation.complex.withHeadInterpretation E with
    lnDefined := fun z => z ∈ Complex.slitPlane }

/-- `PowerExtension.complexWithHeads` over `complexAwayFromLogCut`. -/
noncomputable def powerAwayFromLogCut (E : HeadInterpretation ℂ) : PowerExtension (complexAwayFromLogCut E) where
  pow u p := u ^ p
  powDefined u p := u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

/-- No `ln`. -/
def isLogarithmAndArctanFree : Expr → Bool
  | .app1 .ln _ => false
  | .app1 _ a | .head _ a | .fn _ a => isLogarithmAndArctanFree a
  | .app2 _ a b | .pow a b | .cons a b | .bind _ _ a b => isLogarithmAndArctanFree a && isLogarithmAndArctanFree b
  | _ => true

/-- No `ln` in the body of a binder. -/
def hasLogarithmFreeBinderBodies : Expr → Bool
  | .bind _ _ bs as => isLogarithmAndArctanFree bs && hasLogarithmFreeBinderBodies as
  | .app1 _ a | .head _ a | .fn _ a => hasLogarithmFreeBinderBodies a
  | .app2 _ a b | .pow a b | .cons a b => hasLogarithmFreeBinderBodies a && hasLogarithmFreeBinderBodies b
  | _ => true

local instance memDecidable (a : Expr) (es : List Expr) : Decidable (a ∈ es) :=
  @List.instDecidableMemOfLawfulBEq _ instBEqOfDecidableEq inferInstance a es

/-- `z` is listed in `es` for every `ln(z)` in the expression. -/
def allLogarithmArgumentsAreListed (es : List Expr) : Expr → Bool
  | .app1 .ln a => decide (a ∈ es) && allLogarithmArgumentsAreListed es a
  | .app1 _ a | .head _ a | .fn _ a | .bind _ _ _ a => allLogarithmArgumentsAreListed es a
  | .app2 _ a b | .pow a b | .cons a b => allLogarithmArgumentsAreListed es a && allLogarithmArgumentsAreListed es b
  | _ => true

variable {E : HeadInterpretation ℂ}

/-! Values do not depend on where functions are defined. -/

theorem eval_arguments_bodies_complexAwayFromLogCut (e : Expr) : ∀ env : String → ℂ,
    eval (complexAwayFromLogCut E) env e = eval (FieldInterpretation.complex.withHeadInterpretation E) env e ∧
    evalArguments (complexAwayFromLogCut E) env e = evalArguments (FieldInterpretation.complex.withHeadInterpretation E) env e ∧
    ∀ x, evalBodies (complexAwayFromLogCut E) env x e = evalBodies (FieldInterpretation.complex.withHeadInterpretation E) env x e := by
  induction e with
  | var _ => exact fun _ => ⟨rfl, rfl, fun _ => rfl⟩
  | int _ => exact fun _ => ⟨rfl, rfl, fun _ => rfl⟩
  | const c => exact fun _ => ⟨by cases c; rfl, rfl, fun _ => rfl⟩
  | app1 o a ih =>
    refine fun env => ⟨?_, rfl, fun _ => rfl⟩
    have := (ih env).1
    cases o <;> simp only [eval, this] <;> rfl
  | app2 o a b iha ihb =>
    refine fun env => ⟨?_, rfl, fun _ => rfl⟩
    have h1 := (iha env).1
    have h2 := (ihb env).1
    cases o <;> simp only [eval, h1, h2] <;> rfl
  | pow a b iha ihb =>
    refine fun env => ⟨?_, rfl, fun _ => rfl⟩
    simp only [eval, (iha env).1, (ihb env).1]; rfl
  | nil => exact fun _ => ⟨rfl, rfl, fun _ => rfl⟩
  | cons a b iha ihb =>
    exact fun env => ⟨rfl, by simp only [evalArguments, (iha env).1, (ihb env).2.1],
      fun x => by simp only [evalBodies, (iha _).1, (ihb env).2.2 x]⟩
  | head s a ih => exact fun env => ⟨by simp only [eval, (ih env).2.1]; rfl, rfl, fun _ => rfl⟩
  | fn f a ih => exact fun env => ⟨by simp only [eval, (ih env).2.1]; rfl, rfl, fun _ => rfl⟩
  | bind s x bs as ihb iha =>
    exact fun env => ⟨by simp only [eval, (iha env).2.1, (ihb env).2.2 x]; rfl, rfl, fun _ => rfl⟩

variable {env : String → ℂ}

theorem evalWithPowers_and_evalArgumentsWithPowers_complexAwayFromLogCut (e : Expr) :
    evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env e =
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e ∧
    evalArgumentsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env e =
      evalArgumentsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e := by
  induction e with
  | var _ => exact ⟨rfl, rfl⟩
  | int _ => exact ⟨rfl, rfl⟩
  | const c => exact ⟨by cases c; rfl, rfl⟩
  | app1 o a ih =>
    refine ⟨?_, rfl⟩
    have := ih.1
    cases o <;> simp only [evalWithPowers, this] <;> rfl
  | app2 o a b iha ihb =>
    refine ⟨?_, rfl⟩
    have h1 := iha.1
    have h2 := ihb.1
    cases o <;> simp only [evalWithPowers, h1, h2] <;> rfl
  | pow a b iha ihb => exact ⟨by simp only [evalWithPowers, iha.1, ihb.1]; rfl, rfl⟩
  | nil => exact ⟨rfl, rfl⟩
  | cons a b iha ihb => exact ⟨rfl, by simp only [evalArgumentsWithPowers, iha.1, ihb.2]⟩
  | head s a ih => exact ⟨by simp only [evalWithPowers, ih.2]; rfl, rfl⟩
  | fn f a ih => exact ⟨by simp only [evalWithPowers, ih.2]; rfl, rfl⟩
  | bind s x bs as _ iha =>
    exact ⟨by simp only [evalWithPowers, iha.2, (eval_arguments_bodies_complexAwayFromLogCut bs env).2.2 x]; rfl, rfl⟩

theorem evalWithPowers_complexAwayFromLogCut (e : Expr) :
    evalWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env e =
      evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e :=
  (evalWithPowers_and_evalArgumentsWithPowers_complexAwayFromLogCut e).1

/-- Without `ln`, nothing changes. -/
theorem defined_with_arguments_complexAwayFromLogCut_iff (e : Expr) : isLogarithmAndArctanFree e = true → ∀ env : String → ℂ,
    (Defined (complexAwayFromLogCut E) env e ↔ Defined (FieldInterpretation.complex.withHeadInterpretation E) env e) ∧
    (DefinedArguments (complexAwayFromLogCut E) env e ↔ DefinedArguments (FieldInterpretation.complex.withHeadInterpretation E) env e) ∧
    ∀ x, (DefinedSomewhere (complexAwayFromLogCut E) env x e ↔
        DefinedSomewhere (FieldInterpretation.complex.withHeadInterpretation E) env x e) ∧
      evalBodiesAsFunctions (complexAwayFromLogCut E) env x e = evalBodiesAsFunctions (FieldInterpretation.complex.withHeadInterpretation E) env x e := by
  induction e with
  | var _ | int _ | const _ => exact fun _ _ => ⟨.rfl, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
  | app1 o a ih =>
    refine fun h env => ⟨?_, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
    cases o
    case ln => simp [isLogarithmAndArctanFree] at h
    all_goals
      simp only [Defined, (ih h env).1, (eval_arguments_bodies_complexAwayFromLogCut a env).1]
      try rfl
  | app2 o a b iha ihb =>
    refine fun h env => ⟨?_, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
    simp only [isLogarithmAndArctanFree, Bool.and_eq_true] at h
    have h1 := (iha h.1 env).1
    have h2 := (ihb h.2 env).1
    cases o <;> simp only [Defined, h1, h2, (eval_arguments_bodies_complexAwayFromLogCut a env).1, (eval_arguments_bodies_complexAwayFromLogCut b env).1]
      <;> try rfl
  | pow a b iha ihb =>
    refine fun h env => ⟨?_, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
    simp only [isLogarithmAndArctanFree, Bool.and_eq_true] at h
    simp only [Defined, (iha h.1 env).1, (ihb h.2 env).1, (eval_arguments_bodies_complexAwayFromLogCut a env).1,
      (eval_arguments_bodies_complexAwayFromLogCut b env).1]
    rfl
  | nil => exact fun _ _ => ⟨.rfl, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
  | cons a b iha ihb =>
    intro h env
    simp only [isLogarithmAndArctanFree, Bool.and_eq_true] at h
    refine ⟨.rfl, by simp only [DefinedArguments, (iha h.1 env).1, (ihb h.2 env).2.1], fun x => ⟨?_, ?_⟩⟩
    · simp only [DefinedSomewhere, DefinedSomewhereWithPowers, (iha h.1 _).1, ((ihb h.2 env).2.2 x).1]
    · simp only [evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, (iha h.1 _).1, (eval_arguments_bodies_complexAwayFromLogCut a _).1, ((ihb h.2 env).2.2 x).2]
  | head s a ih =>
    refine fun h env => ⟨?_, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
    simp only [Defined, (ih h env).2.1, (eval_arguments_bodies_complexAwayFromLogCut a env).2.1]; rfl
  | fn f a ih =>
    refine fun h env => ⟨?_, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
    simp only [Defined, (ih h env).2.1, (eval_arguments_bodies_complexAwayFromLogCut a env).2.1]; rfl
  | bind s x bs as ihb iha =>
    refine fun h env => ⟨?_, .rfl, fun _ => ⟨.rfl, rfl⟩⟩
    simp only [isLogarithmAndArctanFree, Bool.and_eq_true] at h
    simp only [Defined, (iha h.2 env).2.1, ((ihb h.1 env).2.2 x).1, ((ihb h.1 env).2.2 x).2,
      (eval_arguments_bodies_complexAwayFromLogCut as env).2.1]
    rfl

/-- What is defined in `complexAwayFromLogCut` is defined. -/
theorem definedWithPowers_and_arguments_of_complexAwayFromLogCut (e : Expr) : (hasLogarithmFreeBinderBodies e = true →
    DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env e →
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e) ∧
    (hasLogarithmFreeBinderBodies e = true → DefinedArgumentsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env e →
      DefinedArgumentsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e) := by
  induction e with
  | var _ | int _ | const _ => exact ⟨fun _ _ => trivial, fun _ h => h⟩
  | app1 o a ih =>
    refine ⟨fun h hd => ?_, fun _ h => h⟩
    have h1 := ih.1 h
    have h2 := evalWithPowers_complexAwayFromLogCut (E := E) (env := env) a
    cases o
    case ln =>
      simp only [DefinedWithPowers, h2] at hd ⊢
      exact ⟨h1 hd.1, Complex.slitPlane_ne_zero hd.2⟩
    all_goals
      simp only [DefinedWithPowers, h2] at hd ⊢
      first
        | exact h1 hd
        | exact ⟨h1 hd.1, hd.2⟩
  | app2 o a b iha ihb =>
    refine ⟨fun h hd => ?_, fun _ h => h⟩
    simp only [hasLogarithmFreeBinderBodies, Bool.and_eq_true] at h
    have h1 := evalWithPowers_complexAwayFromLogCut (E := E) (env := env) a
    have h2 := evalWithPowers_complexAwayFromLogCut (E := E) (env := env) b
    cases o <;> simp only [DefinedWithPowers, h1, h2] at hd ⊢ <;>
      first
        | exact ⟨iha.1 h.1 hd.1, ihb.1 h.2 hd.2⟩
        | exact ⟨iha.1 h.1 hd.1, ihb.1 h.2 hd.2.1, hd.2.2⟩
  | pow a b iha ihb =>
    refine ⟨fun h hd => ?_, fun _ h => h⟩
    simp only [hasLogarithmFreeBinderBodies, Bool.and_eq_true] at h
    simp only [DefinedWithPowers, evalWithPowers_complexAwayFromLogCut (E := E) (env := env) a,
      evalWithPowers_complexAwayFromLogCut (E := E) (env := env) b] at hd ⊢
    exact ⟨iha.1 h.1 hd.1, ihb.1 h.2 hd.2.1, hd.2.2⟩
  | nil => exact ⟨fun _ h => h, fun _ h => h⟩
  | cons a b iha ihb =>
    refine ⟨fun _ h => h, fun h hd => ?_⟩
    simp only [hasLogarithmFreeBinderBodies, Bool.and_eq_true] at h
    exact ⟨iha.1 h.1 hd.1, ihb.2 h.2 hd.2⟩
  | head s a ih =>
    refine ⟨fun h hd => ?_, fun _ h => h⟩
    simp only [DefinedWithPowers, (evalWithPowers_and_evalArgumentsWithPowers_complexAwayFromLogCut a).2] at hd ⊢
    exact ⟨ih.2 h hd.1, hd.2⟩
  | fn f a ih =>
    refine ⟨fun h hd => ?_, fun _ h => h⟩
    simp only [DefinedWithPowers, (evalWithPowers_and_evalArgumentsWithPowers_complexAwayFromLogCut a).2] at hd ⊢
    exact ⟨ih.2 h hd.1, hd.2⟩
  | bind s x bs as _ iha =>
    refine ⟨fun h hd => ?_, fun _ h => h⟩
    simp only [hasLogarithmFreeBinderBodies, Bool.and_eq_true] at h
    have h1 := (defined_with_arguments_complexAwayFromLogCut_iff (E := E) bs h.1 env).2.2 x
    simp only [DefinedWithPowers, h1.1, h1.2, (evalWithPowers_and_evalArgumentsWithPowers_complexAwayFromLogCut as).2] at hd ⊢
    exact ⟨iha.2 h.2 hd.1, hd.2⟩

/-- Where every expression of `es` is off the cut, what is defined is defined in `complexAwayFromLogCut`. -/
theorem definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed {es : List Expr}
    (hes : ∀ e ∈ es, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e ∈
      Complex.slitPlane) (e : Expr) : (hasLogarithmFreeBinderBodies e = true → allLogarithmArgumentsAreListed es e = true →
    DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e →
      DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env e) ∧
    (hasLogarithmFreeBinderBodies e = true → allLogarithmArgumentsAreListed es e = true →
      DefinedArgumentsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e →
        DefinedArgumentsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env e) := by
  induction e with
  | var _ | int _ | const _ => exact ⟨fun _ _ _ => trivial, fun _ _ h => h⟩
  | app1 o a ih =>
    refine ⟨fun h hl hd => ?_, fun _ _ h => h⟩
    have h1 := ih.1 h
    have h2 := evalWithPowers_complexAwayFromLogCut (E := E) (env := env) a
    cases o
    case ln =>
      simp only [allLogarithmArgumentsAreListed, Bool.and_eq_true, decide_eq_true_eq] at hl
      simp only [DefinedWithPowers, h2] at hd ⊢
      exact ⟨h1 hl.2 hd.1, hes _ hl.1⟩
    all_goals
      simp only [DefinedWithPowers, h2] at hd ⊢
      first
        | exact h1 hl hd
        | exact ⟨h1 hl hd.1, hd.2⟩
  | app2 o a b iha ihb =>
    refine ⟨fun h hl hd => ?_, fun _ _ h => h⟩
    simp only [hasLogarithmFreeBinderBodies, allLogarithmArgumentsAreListed, Bool.and_eq_true] at h hl
    have h1 := evalWithPowers_complexAwayFromLogCut (E := E) (env := env) a
    have h2 := evalWithPowers_complexAwayFromLogCut (E := E) (env := env) b
    cases o <;> simp only [DefinedWithPowers, h1, h2] at hd ⊢ <;>
      first
        | exact ⟨iha.1 h.1 hl.1 hd.1, ihb.1 h.2 hl.2 hd.2⟩
        | exact ⟨iha.1 h.1 hl.1 hd.1, ihb.1 h.2 hl.2 hd.2.1, hd.2.2⟩
  | pow a b iha ihb =>
    refine ⟨fun h hl hd => ?_, fun _ _ h => h⟩
    simp only [hasLogarithmFreeBinderBodies, allLogarithmArgumentsAreListed, Bool.and_eq_true] at h hl
    simp only [DefinedWithPowers, evalWithPowers_complexAwayFromLogCut (E := E) (env := env) a,
      evalWithPowers_complexAwayFromLogCut (E := E) (env := env) b] at hd ⊢
    exact ⟨iha.1 h.1 hl.1 hd.1, ihb.1 h.2 hl.2 hd.2.1, hd.2.2⟩
  | nil => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | cons a b iha ihb =>
    refine ⟨fun _ _ h => h, fun h hl hd => ?_⟩
    simp only [hasLogarithmFreeBinderBodies, allLogarithmArgumentsAreListed, Bool.and_eq_true] at h hl
    exact ⟨iha.1 h.1 hl.1 hd.1, ihb.2 h.2 hl.2 hd.2⟩
  | head s a ih =>
    refine ⟨fun h hl hd => ?_, fun _ _ h => h⟩
    simp only [DefinedWithPowers, (evalWithPowers_and_evalArgumentsWithPowers_complexAwayFromLogCut a).2] at hd ⊢
    exact ⟨ih.2 h hl hd.1, hd.2⟩
  | fn f a ih =>
    refine ⟨fun h hl hd => ?_, fun _ _ h => h⟩
    simp only [DefinedWithPowers, (evalWithPowers_and_evalArgumentsWithPowers_complexAwayFromLogCut a).2] at hd ⊢
    exact ⟨ih.2 h hl hd.1, hd.2⟩
  | bind s x bs as _ iha =>
    refine ⟨fun h hl hd => ?_, fun _ _ h => h⟩
    simp only [hasLogarithmFreeBinderBodies, Bool.and_eq_true] at h
    have h1 := (defined_with_arguments_complexAwayFromLogCut_iff (E := E) bs h.1 env).2.2 x
    simp only [DefinedWithPowers, h1.1, h1.2, (evalWithPowers_and_evalArgumentsWithPowers_complexAwayFromLogCut as).2] at hd ⊢
    exact ⟨iha.2 h.2 hl hd.1, hd.2⟩

theorem hasLogarithmFreeBinderBodies_and_allLogarithmArgumentsAreListed_of_isLogarithmAndArctanFree : ∀ {e : Expr}, isLogarithmAndArctanFree e = true → hasLogarithmFreeBinderBodies e = true ∧ allLogarithmArgumentsAreListed [] e = true
  | .var _, _ | .int _, _ | .const _, _ | .nil, _ => ⟨rfl, rfl⟩
  | .app1 o a, h => by
    cases o
    case ln => simp [isLogarithmAndArctanFree] at h
    all_goals exact hasLogarithmFreeBinderBodies_and_allLogarithmArgumentsAreListed_of_isLogarithmAndArctanFree (e := a) h
  | .head _ a, h | .fn _ a, h => hasLogarithmFreeBinderBodies_and_allLogarithmArgumentsAreListed_of_isLogarithmAndArctanFree (e := a) h
  | .app2 _ a b, h | .pow a b, h | .cons a b, h => by
    simp only [isLogarithmAndArctanFree, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := hasLogarithmFreeBinderBodies_and_allLogarithmArgumentsAreListed_of_isLogarithmAndArctanFree h.1
    obtain ⟨h3, h4⟩ := hasLogarithmFreeBinderBodies_and_allLogarithmArgumentsAreListed_of_isLogarithmAndArctanFree h.2
    simp only [hasLogarithmFreeBinderBodies, allLogarithmArgumentsAreListed, h1, h2, h3, h4, Bool.and_self, and_self]
  | .bind _ _ bs as, h => by
    simp only [isLogarithmAndArctanFree, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := hasLogarithmFreeBinderBodies_and_allLogarithmArgumentsAreListed_of_isLogarithmAndArctanFree h.2
    simp only [hasLogarithmFreeBinderBodies, allLogarithmArgumentsAreListed, h.1, h1, h2, Bool.and_self, and_self]

/-- Without `ln`, nothing changes for the functions of a predicate. -/
theorem definedSomewhere_and_evalBodiesAsFunctionsWithPowers_complexAwayFromLogCut (x : String) : ∀ {b : Expr}, isLogarithmAndArctanFree b = true →
    (DefinedSomewhereWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env x b ↔
        DefinedSomewhereWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env x b) ∧
      evalBodiesAsFunctionsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env x b =
        evalBodiesAsFunctionsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env x b
  | .cons a b, h => by
    simp only [isLogarithmAndArctanFree, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := definedSomewhere_and_evalBodiesAsFunctionsWithPowers_complexAwayFromLogCut x h.2
    obtain ⟨h3, h4⟩ := hasLogarithmFreeBinderBodies_and_allLogarithmArgumentsAreListed_of_isLogarithmAndArctanFree h.1
    have hd : ∀ v, DefinedWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) (Function.update env x v) a ↔
        DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env x v) a :=
      fun v => ⟨(definedWithPowers_and_arguments_of_complexAwayFromLogCut a).1 h3, (definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed (es := []) (by simp) a).1 h3 h4⟩
    exact ⟨by simp only [DefinedSomewhereWithPowers, hd, h1], by simp only [evalBodiesAsFunctionsWithPowers, hd, evalWithPowers_complexAwayFromLogCut, h2]⟩
  | .var _, _ | .int _, _ | .const _, _ | .nil, _ | .app1 _ _, _ | .app2 _ _ _, _ | .pow _ _, _
  | .head _ _, _ | .fn _ _, _ | .bind _ _ _ _, _ => ⟨Iff.rfl, rfl⟩

/-- A condition without `ln`. -/
def isLogarithmFreeCondition : Condition → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b =>
    hasLogarithmFreeBinderBodies a && hasLogarithmFreeBinderBodies b && allLogarithmArgumentsAreListed [] a && allLogarithmArgumentsAreListed [] b
  | .int a | .nint a | .rat a | .nrat a | .defined a => hasLogarithmFreeBinderBodies a && allLogarithmArgumentsAreListed [] a
  | .or c d => isLogarithmFreeCondition c && isLogarithmFreeCondition d
  | .pred _ _ b a => isLogarithmAndArctanFree b && hasLogarithmFreeBinderBodies a && allLogarithmArgumentsAreListed [] a

theorem conditionHoldsWithPowers_complexAwayFromLogCut : ∀ {c : Condition}, isLogarithmFreeCondition c = true →
    ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c →
      ConditionHoldsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E) env c
  | .ne a b, h, hc | .gt a b, h, hc | .eq a b, h, hc | .ge a b, h, hc => by
    simp only [isLogarithmFreeCondition, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have k1 := (definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed (E := E) (env := env) (es := []) (by simp) a).1 h1 h3
    have k2 := (definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed (E := E) (env := env) (es := []) (by simp) b).1 h2 h4
    simp only [ConditionHoldsWithPowers, evalWithPowers_complexAwayFromLogCut (E := E) (env := env) a,
      evalWithPowers_complexAwayFromLogCut (E := E) (env := env) b] at hc ⊢
    exact ⟨k1 hc.1, k2 hc.2.1, hc.2.2⟩
  | .int a, h, hc | .nint a, h, hc | .rat a, h, hc | .nrat a, h, hc => by
    simp only [isLogarithmFreeCondition, Bool.and_eq_true] at h
    have k1 := (definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed (E := E) (env := env) (es := []) (by simp) a).1 h.1 h.2
    simp only [ConditionHoldsWithPowers, evalWithPowers_complexAwayFromLogCut (E := E) (env := env) a] at hc ⊢
    exact ⟨k1 hc.1, hc.2⟩
  | .defined a, h, hc => by
    simp only [isLogarithmFreeCondition, Bool.and_eq_true] at h
    exact (definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed (E := E) (env := env) (es := []) (by simp) a).1 h.1 h.2 hc
  | .or c d, h, hc => by
    simp only [isLogarithmFreeCondition, Bool.and_eq_true] at h
    exact hc.imp (conditionHoldsWithPowers_complexAwayFromLogCut h.1) (conditionHoldsWithPowers_complexAwayFromLogCut h.2)
  | .pred s x b a, h, hc => by
    simp only [isLogarithmFreeCondition, Bool.and_eq_true] at h
    have h1 := definedSomewhere_and_evalBodiesAsFunctionsWithPowers_complexAwayFromLogCut (E := E) (env := env) x h.1.1
    simp only [ConditionHoldsWithPowers, h1.1, h1.2, (evalWithPowers_and_evalArgumentsWithPowers_complexAwayFromLogCut a).2] at hc ⊢
    exact ⟨(definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed (E := E) (env := env) (es := []) (by simp) a).2 h.1.2 h.2 hc.1,
      hc.2⟩

variable {x : String} {cs : List Condition} {F G : Expr} {es : List Expr}
  {ints : List (String × Expr)}

/-- A rule holds off the cuts over ℂ if it holds in `complexAwayFromLogCut`. -/
theorem reductionHoldsForAllExponents_awayFromBranchCuts (hF : hasLogarithmFreeBinderBodies F = true) (hG : hasLogarithmFreeBinderBodies G = true)
    (hi : ∀ i ∈ ints, hasLogarithmFreeBinderBodies i.2 = true) (hl : allLogarithmArgumentsAreListed es F = true)
    (hcs : ∀ c ∈ cs, isLogarithmFreeCondition c = true)
    (h : ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) x cs F G ints) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs
      (undefinedOnBranchCutsOf F es) G ints := by
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 hv
  obtain ⟨h1, h2⟩ := h env (fun c hm => conditionHoldsWithPowers_complexAwayFromLogCut (hcs c hm) (hc c hm)) t
    (ht'.mono fun v hv => (definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed (fun e he => (hv.2 e he).2) F).1 hF hl hv.1)
  refine ⟨fun i him => (h1 i him).mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut i.2).1 (hi i him),
    fun Φ hΦ => ?_⟩
  obtain ⟨h3, h4⟩ := h2 Φ fun i him => by
    rw [evalWithPowers_complexAwayFromLogCut i.2]; exact hΦ i him
  refine ⟨h3.mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut G).1 hG, ?_⟩
  simp only [evalWithPowers_complexAwayFromLogCut] at h4
  simpa only [evalWithPowers_undefinedOnBranchCutsOf] using h4

/-- `reductionHoldsForAllExponents_awayFromBranchCuts` for a rule without residual integrals. -/
theorem antiderivativeHoldsForAllExponents_awayFromBranchCuts (hF : hasLogarithmFreeBinderBodies F = true) (hG : hasLogarithmFreeBinderBodies G = true)
    (hl : allLogarithmArgumentsAreListed es F = true) (hcs : ∀ c ∈ cs, isLogarithmFreeCondition c = true)
    (h : AntiderivativeHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) x cs F G) :
    AntiderivativeHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs
      (undefinedOnBranchCutsOf F es) G := by
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 hv
  obtain ⟨h1, h2⟩ := h env (fun c hm => conditionHoldsWithPowers_complexAwayFromLogCut (hcs c hm) (hc c hm)) t
    (ht'.mono fun v hv => (definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed (fun e he => (hv.2 e he).2) F).1 hF hl hv.1)
  refine ⟨h1.mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut G).1 hG, ?_⟩
  simp only [evalWithPowers_complexAwayFromLogCut] at h2
  simpa only [evalWithPowers_undefinedOnBranchCutsOf] using h2

/-- What `holdsForAllExponentsWithHeads_awayFromBranchCuts` asks of a rule besides its proof; `by decide` shows it. -/
def satisfiesOffCutRequirements (r : CalculusRule) : Bool :=
  decide (r.shape = .antideriv ∨ r.shape = .antiderivRec) && r.excluded.isEmpty &&
    !r.offCutComplex.isEmpty && hasLogarithmFreeBinderBodies r.body && hasLogarithmFreeBinderBodies r.result &&
    r.integrals.all (hasLogarithmFreeBinderBodies ·.2) && allLogarithmArgumentsAreListed r.offCutComplex r.body && r.conditions.all isLogarithmFreeCondition

/-- **A rule off its branch cuts over ℂ**, from a proof in `complexAwayFromLogCut`. -/
theorem holdsForAllExponentsWithHeads_awayFromBranchCuts {hs : List HeadSemantics} {r : CalculusRule} (hr : satisfiesOffCutRequirements r = true)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs →
      r.HoldsAwayFromExcludedPointsWithPowers (complexAwayFromLogCut E) (powerAwayFromLogCut E)) : r.HoldsForAllExponentsWithHeads hs .complex := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  have h2 := h E hE
  simp only [satisfiesOffCutRequirements, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Bool.not_eq_true', List.all_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨hshape, hex⟩, hne⟩, hF⟩, hG⟩, hi⟩, hl⟩, hcs⟩ := hr
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · simp [hes] at hne
  · rw [hes] at h1 hl
    refine ⟨h1, ?_⟩
    simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, hex, CalculusRule.HoldsForIntegrandWithPowers] at h2 ⊢
    rcases hshape with hs | hs
    · simp only [hs] at h2 ⊢
      exact antiderivativeHoldsForAllExponents_awayFromBranchCuts hF hG hl hcs h2
    · simp only [hs] at h2 ⊢
      exact reductionHoldsForAllExponents_awayFromBranchCuts hF hG hi hl hcs h2

/-! ### What holds in `complexAwayFromLogCut` -/

theorem InterpretationLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : InterpretationLaws (complexAwayFromLogCut E) (powerAwayFromLogCut E) :=
  let L := complexWithHeads E
  let K := L.pow
  let F := L.fn
  ⟨⟨K.ne_zero, K.int_defined, K.shift_defined, K.pow_add_int, K.pow_int, K.deriv, K.defined_nhds⟩,
    ⟨L.alg.add, L.alg.mul_int, L.alg.ne_zero, L.alg.mul_base,
      fun u p h => L.alg.const_base u p (Complex.slitPlane_ne_zero h)⟩,
    ⟨F.sin, F.cos, F.sq, F.cos_two, F.sin_two, F.sin_add, F.cos_add, F.tan_eq, F.cot_eq, F.sec_eq,
      F.csc_eq, F.tan_ne, F.sec_ne, F.cot_ne, F.csc_ne, F.tan_of, F.sec_of, F.cot_of, F.csc_of,
      F.exp, F.exp_ne, F.exp_add, F.sinh, F.cosh, F.hsq, F.sinh_def, F.cosh_def, F.half, F.sinh_exp,
      F.cosh_exp, F.exp_neg, F.tanh_eq, F.coth_eq, F.sech_eq, F.csch_eq, F.tanh_ne, F.sech_ne,
      F.coth_ne, F.csch_ne, F.tanh_of, F.sech_of, F.coth_of, F.csch_of⟩,
    L.root_sq, L.root_pow, L.pow_half, L.root_of_half, L.root_of_pos, L.root_zero,
    L.sinh_defined, L.cosh_defined⟩

theorem LogDerivativeLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : LogDerivativeLaws (complexAwayFromLogCut E) where
  ln _ h := Complex.hasDerivAt_log h
  ln_ne _ h := Complex.slitPlane_ne_zero h
  nhds _ h := Complex.isOpen_slitPlane.mem_nhds h

theorem StrictOrderLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : StrictOrderLaws (complexAwayFromLogCut E) :=
  ⟨StrictOrderLaws.complex.ne, StrictOrderLaws.complex.trans⟩

/-- Off the cut of `arctan(z)`, the logarithm in its definition is off its own cut. -/
theorem arctan_logarithm_argument_mem_slitPlane {z : ℂ} (h : 1 + z ^ 2 ∈ Complex.slitPlane) :
    1 - z * Complex.I ≠ 0 ∧ (1 + z * Complex.I) / (1 - z * Complex.I) ∈ Complex.slitPlane := by
  have hf : 1 + z ^ 2 = (1 + z * Complex.I) * (1 - z * Complex.I) := by
    linear_combination z ^ 2 * Complex.I_sq
  have h2 : 1 - z * Complex.I ≠ 0 := fun h0 => Complex.slitPlane_ne_zero h (by rw [hf, h0, mul_zero])
  refine ⟨h2, by_contra fun hn => ?_⟩
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
  obtain ⟨r, hr⟩ : ∃ r : ℝ, (1 + z * Complex.I) / (1 - z * Complex.I) = r :=
    ⟨_, Complex.ext rfl hn.2⟩
  rw [hr, Complex.ofReal_re] at hn
  have h3 : 1 + z * Complex.I = r * (1 - z * Complex.I) := (div_eq_iff h2).1 hr
  have h4 : (r : ℂ) + 1 ≠ 0 := fun h0 => two_ne_zero (α := ℂ) (by linear_combination h3 +
    (1 - z * Complex.I) * h0)
  have h5 : 1 - z * Complex.I = ((2 / (r + 1) : ℝ) : ℂ) := by
    push_cast
    rw [eq_div_iff h4]
    linear_combination -h3
  have h6 : 1 + z ^ 2 = ((r * (2 / (r + 1)) ^ 2 : ℝ) : ℂ) := by
    rw [hf, h3, h5]; push_cast; ring
  rw [h6, Complex.ofReal_mem_slitPlane] at h
  exact absurd h (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg hn.1 (sq_nonneg _)))

theorem hasDerivAt_arctan_complex {z : ℂ} (h : 1 + z ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt Complex.arctan (1 + z ^ 2)⁻¹ z := by
  obtain ⟨h1, h2⟩ := arctan_logarithm_argument_mem_slitPlane h
  have h3 : 1 + z * Complex.I ≠ 0 := fun h0 => Complex.slitPlane_ne_zero h2 (by rw [h0, zero_div])
  have hm : HasDerivAt (fun w : ℂ => w * Complex.I) Complex.I z := by
    simpa using (hasDerivAt_id z).mul_const Complex.I
  refine ((((hm.const_add 1).fun_div (hm.const_sub 1) h1).clog h2).const_mul
    (-Complex.I / 2)).congr_deriv ?_
  have hf : 1 + z ^ 2 = (1 + z * Complex.I) * (1 - z * Complex.I) := by
    linear_combination z ^ 2 * Complex.I_sq
  rw [hf, show Complex.I * (1 - z * Complex.I) - (1 + z * Complex.I) * -Complex.I = 2 * Complex.I by
    ring]
  generalize 1 + z * Complex.I = A at *
  generalize 1 - z * Complex.I = B at *
  rw [show -Complex.I / 2 * (2 * Complex.I / B ^ 2 / (A / B)) = -(Complex.I * Complex.I) / (A * B) by
    field_simp, Complex.I_mul_I, neg_neg, one_div]

theorem ArctanDerivativeLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : ArctanDerivativeLaws (complexAwayFromLogCut E) where
  ne _ h := Complex.slitPlane_ne_zero h
  arctan u h := by
    exact hasDerivAt_arctan_complex h
  nhds u h := (by fun_prop : ContinuousAt (fun z : ℂ => 1 + z ^ 2) u).preimage_mem_nhds
    (Complex.isOpen_slitPlane.mem_nhds h)

theorem ExponentialBaseLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : ExponentialBaseLaws (complexAwayFromLogCut E) (powerAwayFromLogCut E) where
  rigid F q t hq h := by
    by_cases hF : F ∈ Complex.slitPlane
    · exact .inr ⟨hF, fun p =>
        ⟨.inl hF, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hF) p⟩⟩
    · exact .inl (eventually_eq_of_continuousAt_of_eventually_int hq (h.mono fun v hv => (hv.resolve_left hF).2))
  ln_ne F hF h1 := (complex E).ln_ne F (Complex.slitPlane_ne_zero hF) h1

/-! ### Which arguments of logarithms vary

For `branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear`: the arguments of the logarithms in RUBI's rules have a nonzero derivative. -/

variable {t : ℂ}

theorem pow_defined_of_definedWithPowers {env : String → ℂ} {x n : String} (a : Expr) (hn : n ≠ x)
    (h : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env x v) (.pow a (.var n))) :
    ∀ᶠ v in 𝓝 t, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env x v) a ∈ Complex.slitPlane ∨
      (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env x v) a ≠ 0 ∧ ∃ k : ℤ, env n = k) :=
  h.mono fun v hv => by
    have h1 := hv.2.2.resolve_left (by simp [Expr.closed])
    simpa [evalWithPowers, hn, PowerExtension.complexWithHeads] using h1

/-- Where `1/u` is defined, `u` is not zero. -/
theorem ne_zero_of_definedWithPowers_inv {env : String → ℂ} {x : String} (a : Expr)
    (h : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env x v) (.pow a (.int (-1)))) :
    ∀ᶠ v in 𝓝 t, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env x v) a ≠ 0 :=
  h.mono fun v hv => by
    have := hv.2.2
    simp [evalWithPowers] at this
    exact (PowerDerivativeLaws.complexWithHeads E).ne_zero_of_ne_zero_or_powDefined_neg_one this

/-- `c x^n`. -/
theorem hasNonzeroDerivativeNear_mul_pow {env : String → ℂ} {x c n : String} (hcx : c ≠ x) (hnx : n ≠ x)
    (hc : env c ≠ 0) (hn : env n ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env x v) (.pow (.var x) (.var n))) :
    HasNonzeroDerivativeNear t fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env x v) (.app2 .mul (.var c) (.pow (.var x) (.var n))) :=
  (((HasNonzeroDerivativeNear.var t).pow hn (by simpa [evalWithPowers] using pow_defined_of_definedWithPowers _ hnx h)).const_mul hc).congr fun v => by
    simp [evalWithPowers, hcx, hnx, PowerExtension.complexWithHeads]

/-- `BranchCutsAreThin` for a rule whose only branch cut is that of `ln(c x^n)`. -/
theorem branchCutsAreThin_mul_pow {cs : List Condition} {F : Expr} {x c n : String} (hcx : c ≠ x) (hnx : n ≠ x)
    (hc : .ne (.var c) (.int 0) ∈ cs) (hn : .ne (.var n) (.int 0) ∈ cs)
    (hw : containsSubterm (.app2 .mul (.var c) (.pow (.var x) (.var n))) F = true)
    (hw' : containsSubterm (.pow (.var x) (.var n)) F = true) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F
      [.app2 .mul (.var c) (.pow (.var x) (.var n))] :=
  branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (by simpa using hw) fun env hcs t hF e he => by
    obtain rfl := List.mem_singleton.1 he
    have h1 := hcs _ hc
    have h2 := hcs _ hn
    simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Int.cast_zero, true_and] at h1 h2
    exact hasNonzeroDerivativeNear_mul_pow hcx hnx h1 h2 (hF _ hw')

end OSR.Toolkit
