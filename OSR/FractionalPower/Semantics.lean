module

public import OSR.Calculus
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.String.Basic

@[expose] public section

/-!
# Fractional powers: a versioned extension of the OSR v1 semantics

OSR v1 interprets `arith1#power(u, p)` only where the exponent `p` is an
integer (`OSR.eval`, `OSR.Defined`).  This module defines the extension
`fractional_powers/1`, a second interpretation of the **same** rule data in
which non-integer exponents have a meaning:

| Domain | Value of `u ^ p` | Defined where |
|---|---|---|
| ℝ | `Real.rpow u p` | `0 < u`, or `u ≠ 0` and `p ∈ ℤ` |
| ℂ | principal `Complex.cpow u p` | `u ∈ Complex.slitPlane`, or `u ≠ 0` and `p ∈ ℤ` |

and in addition, as in v1, wherever the exponent is a closed expression (no
variables) with an integer value `k`, and `k ≥ 0` or `u ≠ 0`.

So a statically integral power such as `a ^ 2` or `(b c) ^ (-1)` keeps its v1
meaning, including `0 ^ 2 = 0`.  A power whose exponent mentions a variable,
such as `(a + b x) ^ m`, is defined only at a positive real base (ℝ), a base
off the cut (ℂ), or a nonzero base where the exponent's value is an integer:
a negative real base is never given a non-integer power, and the reduction
formulas, which shift such exponents by integers, never meet a zero base.
At every defined power the value is the v1 integer power when the exponent is
an integer (`evalWithPowers_eq_eval`).  Every other symbol keeps its v1 meaning.

The statements of the extension (`CalculusRule.HoldsForAllExponents`) have exactly the shape of
the v1 statements (`CalculusRule.Holds`) with `evalF`/`DefinedWithPowers` in place of
`eval`/`Defined`.  A theorem of `CalculusRule.HoldsForAllExponents r d` is a separate verification
record; it never changes the status of the v1 record of `r`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- Identifier and version of this extension in exported records. -/
def extensionId : String := "fractional_powers/1"

/-- The meaning of `arith1#power` in the extension: its value and where it is
defined, as functions of the base and the exponent. -/
structure PowerExtension {α : Type} [Field α] (I : FieldInterpretation α) where
  pow : α → α → α
  powDefined : α → α → Prop

/-- The real extension: `Real.rpow` at a positive base, or at a nonzero base
with an integer exponent. -/
noncomputable def PowerExtension.real : PowerExtension FieldInterpretation.real where
  pow u p := u ^ p
  powDefined u p := 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

/-- The complex extension: the principal `Complex.cpow` off the cut, or at a
nonzero base with an integer exponent. -/
noncomputable def PowerExtension.complex : PowerExtension FieldInterpretation.complex where
  pow u p := u ^ p
  powDefined u p := u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

/-- An expression without variables. -/
@[simp] def _root_.OSR.Expr.closed : Expr → Bool
  | .var _ => false
  | .int _ => true
  | .const _ => true
  | .app1 _ a => a.closed
  | .app2 _ a b => a.closed && b.closed
  | .pow a e => a.closed && e.closed
  | .nil | .cons _ _ | .head _ _ | .fn _ _ | .bind _ _ _ _ => false

variable {α : Type} [Field α]

mutual
/-- The value of an expression in the extension: `eval` with powers read by
the extension.  The bodies of a binder head are read in the v1 semantics
(`evalBodies`, `evalBodiesAsFunctions`).  The functions of a predicate are read with the
powers of the extension (`evalBodiesAsFunctionsWithPowers`, see `ConditionHoldsWithPowers`). -/
def evalWithPowers (I : FieldInterpretation α) (P : PowerExtension I) (env : String → α) : Expr → α
  | .var n => env n
  | .int z => (z : α)
  | .const .pi => I.pi
  | .app1 .neg a => -evalWithPowers I P env a
  | .app1 .sin a => I.sin (evalWithPowers I P env a)
  | .app1 .cos a => I.cos (evalWithPowers I P env a)
  | .app1 .tan a => I.tan (evalWithPowers I P env a)
  | .app1 .arctan a => I.arctan (evalWithPowers I P env a)
  | .app1 .exp a => I.exp (evalWithPowers I P env a)
  | .app1 .ln a => I.ln (evalWithPowers I P env a)
  | .app1 o a => I.fn o (evalWithPowers I P env a)
  | .app2 .add a b => evalWithPowers I P env a + evalWithPowers I P env b
  | .app2 .sub a b => evalWithPowers I P env a - evalWithPowers I P env b
  | .app2 .mul a b => evalWithPowers I P env a * evalWithPowers I P env b
  | .app2 .div a b => evalWithPowers I P env a / evalWithPowers I P env b
  | .app2 .root a b => I.root (evalWithPowers I P env a) (evalWithPowers I P env b)
  | .pow a e => P.pow (evalWithPowers I P env a) (evalWithPowers I P env e)
  | .nil | .cons _ _ => 0
  | .head s as => I.ext.head s (evalArgumentsWithPowers I P env as)
  | .fn f as => I.ext.fn f (evalArgumentsWithPowers I P env as)
  | .bind s x bs as => I.ext.bind s (evalBodies I env x bs) (evalArgumentsWithPowers I P env as)

/-- The values of an argument list in the extension. -/
def evalArgumentsWithPowers (I : FieldInterpretation α) (P : PowerExtension I) (env : String → α) : Expr → List α
  | .cons a as => evalWithPowers I P env a :: evalArgumentsWithPowers I P env as
  | _ => []
end

mutual
/-- Definedness in the extension: `Defined` with powers defined as the
extension says. -/
def DefinedWithPowers (I : FieldInterpretation α) (P : PowerExtension I) (env : String → α) : Expr → Prop
  | .var _ => True
  | .int _ => True
  | .const _ => True
  | .app1 .tan a => DefinedWithPowers I P env a ∧ I.tanDefined (evalWithPowers I P env a)
  | .app1 .arctan a => DefinedWithPowers I P env a ∧ I.arctanDefined (evalWithPowers I P env a)
  | .app1 .ln a => DefinedWithPowers I P env a ∧ I.lnDefined (evalWithPowers I P env a)
  | .app1 .exp a => DefinedWithPowers I P env a
  | .app1 .neg a => DefinedWithPowers I P env a
  | .app1 .sin a => DefinedWithPowers I P env a
  | .app1 .cos a => DefinedWithPowers I P env a
  | .app1 o a => DefinedWithPowers I P env a ∧ I.fnDefined o (evalWithPowers I P env a)
  | .app2 .div a b => DefinedWithPowers I P env a ∧ DefinedWithPowers I P env b ∧ evalWithPowers I P env b ≠ 0
  | .app2 .root a b => DefinedWithPowers I P env a ∧ DefinedWithPowers I P env b ∧
      I.rootDefined (evalWithPowers I P env a) (evalWithPowers I P env b)
  | .app2 .add a b => DefinedWithPowers I P env a ∧ DefinedWithPowers I P env b
  | .app2 .sub a b => DefinedWithPowers I P env a ∧ DefinedWithPowers I P env b
  | .app2 .mul a b => DefinedWithPowers I P env a ∧ DefinedWithPowers I P env b
  | .pow a e => DefinedWithPowers I P env a ∧ DefinedWithPowers I P env e ∧
      ((e.closed = true ∧ ∃ n, I.toInt? (evalWithPowers I P env e) = some n ∧ (n < 0 → evalWithPowers I P env a ≠ 0)) ∨
        P.powDefined (evalWithPowers I P env a) (evalWithPowers I P env e))
  | .nil | .cons _ _ => False
  | .head s as => DefinedArgumentsWithPowers I P env as ∧ I.ext.headDefined s (evalArgumentsWithPowers I P env as)
  | .fn f as => DefinedArgumentsWithPowers I P env as ∧ I.ext.fnDefined f (evalArgumentsWithPowers I P env as)
  | .bind s x bs as => DefinedArgumentsWithPowers I P env as ∧ DefinedSomewhere I env x bs ∧
      I.ext.bindDefined s (evalBodiesAsFunctions I env x bs) (evalArgumentsWithPowers I P env as)

/-- Every element of an argument list is defined in the extension. -/
def DefinedArgumentsWithPowers (I : FieldInterpretation α) (P : PowerExtension I) (env : String → α) : Expr → Prop
  | .nil => True
  | .cons a as => DefinedWithPowers I P env a ∧ DefinedArgumentsWithPowers I P env as
  | _ => False
end

/-- The functions of `x` a list of bodies denotes, with their domains, in the extension
(as `evalBodiesAsFunctions`): `x ^ m` has values for every `m`. -/
def evalBodiesAsFunctionsWithPowers (I : FieldInterpretation α) (P : PowerExtension I) (env : String → α) (x : String) : Expr → List (PartialFunction α)
  | .cons b bs => ⟨fun v => evalWithPowers I P (Function.update env x v) b,
      fun v => DefinedWithPowers I P (Function.update env x v) b⟩ :: evalBodiesAsFunctionsWithPowers I P env x bs
  | _ => []

/-- Every body is defined at some value of `x` in the extension (as `DefinedSomewhere`). -/
def DefinedSomewhereWithPowers (I : FieldInterpretation α) (P : PowerExtension I) (env : String → α) (x : String) :
    Expr → Prop
  | .nil => True
  | .cons b bs => (∃ v, DefinedWithPowers I P (Function.update env x v) b) ∧ DefinedSomewhereWithPowers I P env x bs
  | _ => False

/-- Meaning of a condition in the extension (as `Condition.Holds`).  The functions a predicate is about
are read in the extension too: a condition on `x ^ m` is about every `m`, not only integers. -/
def ConditionHoldsWithPowers (I : FieldInterpretation α) (P : PowerExtension I) (env : String → α) : Condition → Prop
  | .ne a b => DefinedWithPowers I P env a ∧ DefinedWithPowers I P env b ∧ evalWithPowers I P env a ≠ evalWithPowers I P env b
  | .gt a b => DefinedWithPowers I P env a ∧ DefinedWithPowers I P env b ∧ I.lt (evalWithPowers I P env b) (evalWithPowers I P env a)
  | .eq a b => DefinedWithPowers I P env a ∧ DefinedWithPowers I P env b ∧ evalWithPowers I P env a = evalWithPowers I P env b
  | .int a => DefinedWithPowers I P env a ∧ ∃ n, I.toInt? (evalWithPowers I P env a) = some n
  | .ge a b => DefinedWithPowers I P env a ∧ DefinedWithPowers I P env b ∧
      (I.lt (evalWithPowers I P env b) (evalWithPowers I P env a) ∨ evalWithPowers I P env a = evalWithPowers I P env b)
  | .or c d => ConditionHoldsWithPowers I P env c ∨ ConditionHoldsWithPowers I P env d
  | .nint a => DefinedWithPowers I P env a ∧ ¬ ∃ n, I.toInt? (evalWithPowers I P env a) = some n
  | .rat a => DefinedWithPowers I P env a ∧ ∃ q : ℚ, evalWithPowers I P env a = (q : α)
  | .nrat a => DefinedWithPowers I P env a ∧ ¬ ∃ q : ℚ, evalWithPowers I P env a = (q : α)
  | .defined a => DefinedWithPowers I P env a
  | .pred s x b a => DefinedArgumentsWithPowers I P env a ∧ DefinedSomewhereWithPowers I P env x b ∧
      I.ext.pred s (evalBodiesAsFunctionsWithPowers I P env x b) (evalArgumentsWithPowers I P env a)

@[simp] theorem toInt?_ofNat (I : FieldInterpretation α) (n : ℕ) [n.AtLeastTwo] :
    I.toInt? (no_index (OfNat.ofNat n : α)) = some (OfNat.ofNat n) :=
  (I.toInt?_eq _ _).2 (by norm_cast)

@[simp] theorem toInt?_neg_ofNat (I : FieldInterpretation α) (n : ℕ) [n.AtLeastTwo] :
    I.toInt? (-(no_index (OfNat.ofNat n : α))) = some (-(OfNat.ofNat n)) :=
  (I.toInt?_eq _ _).2 (by push_cast; rfl)

@[simp] theorem toInt?_one (I : FieldInterpretation α) : I.toInt? (1 : α) = some 1 := by
  simpa using I.toInt?_cast 1

@[simp] theorem toInt?_neg_one (I : FieldInterpretation α) : I.toInt? (-1 : α) = some (-1) := by
  simpa using I.toInt?_cast (-1)

@[simp] theorem toInt?_zero (I : FieldInterpretation α) : I.toInt? (0 : α) = some 0 := by
  simpa using I.toInt?_cast 0

/-- On a v1-defined expression the extension has the v1 value, provided the
extension's power agrees with the integer power at integer exponents. -/
theorem evalWithPowers_eq_eval_and (I : FieldInterpretation α) (P : PowerExtension I)
    (hP : ∀ (u : α) (k : ℤ), P.pow u k = u ^ k) (env : String → α) (e : Expr) :
    (Defined I env e → evalWithPowers I P env e = eval I env e) ∧
      (DefinedArguments I env e → evalArgumentsWithPowers I P env e = evalArguments I env e) := by
  induction e with
  | var n => exact ⟨by simp [evalWithPowers, eval], by simp [DefinedArguments]⟩
  | int n => exact ⟨by simp [evalWithPowers, eval], by simp [DefinedArguments]⟩
  | const c => exact ⟨by cases c; simp [evalWithPowers, eval], by simp [DefinedArguments]⟩
  | app1 op a ih =>
      refine ⟨?_, by simp [DefinedArguments]⟩
      obtain ⟨ih, -⟩ := ih
      cases op <;> simp only [Defined, evalWithPowers, eval] at * <;> aesop
  | app2 op a b iha ihb =>
      refine ⟨?_, by simp [DefinedArguments]⟩
      obtain ⟨iha, -⟩ := iha
      obtain ⟨ihb, -⟩ := ihb
      cases op <;> simp only [Defined, evalWithPowers, eval] at * <;> aesop
  | pow a e iha ihe =>
      refine ⟨?_, by simp [DefinedArguments]⟩
      intro h
      obtain ⟨ha, he, n, hn, -⟩ := h
      rw [evalWithPowers, iha.1 ha, ihe.1 he, (I.toInt?_eq _ _).1 hn, hP, eval_pow_of_toInt?_eq_some hn]
  | nil => exact ⟨by simp [Defined], by simp [evalArgumentsWithPowers, evalArguments]⟩
  | cons a r iha ihr =>
      refine ⟨by simp [Defined], fun h => ?_⟩
      simp only [DefinedArguments] at h
      simp only [evalArgumentsWithPowers, evalArguments, iha.1 h.1, ihr.2 h.2]
  | head s a iha =>
      refine ⟨fun h => ?_, by simp [DefinedArguments]⟩
      simp only [Defined] at h
      simp only [evalWithPowers, eval, iha.2 h.1]
  | fn f a iha =>
      refine ⟨fun h => ?_, by simp [DefinedArguments]⟩
      simp only [Defined] at h
      simp only [evalWithPowers, eval, iha.2 h.1]
  | bind s x b a ihb iha =>
      refine ⟨fun h => ?_, by simp [DefinedArguments]⟩
      simp only [Defined] at h
      simp only [evalWithPowers, eval, iha.2 h.1]

/-- On a v1-defined expression the extension has the v1 value, provided the
extension's power agrees with the integer power at integer exponents. -/
theorem evalWithPowers_eq_eval (I : FieldInterpretation α) (P : PowerExtension I)
    (hP : ∀ (u : α) (k : ℤ), P.pow u k = u ^ k) (env : String → α) (e : Expr) :
    Defined I env e → evalWithPowers I P env e = eval I env e :=
  (evalWithPowers_eq_eval_and I P hP env e).1

theorem PowerExtension.real_pow_int (u : ℝ) (k : ℤ) : real.pow u k = u ^ k :=
  Real.rpow_intCast u k

theorem PowerExtension.complex_pow_int (u : ℂ) (k : ℤ) : complex.pow u k = u ^ k :=
  Complex.cpow_intCast u k

/-! ## Statements

The v1 statements of `OSR.Calculus`, with the extension's evaluation. -/

section Statements

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `diff(λx. F) = λx. G` under conditions, in the extension. -/
def DerivativeHoldsForAllExponents (I : FieldInterpretation 𝕜) (P : PowerExtension I) (x : String) (cs : List Condition)
    (F G : Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) →
      DefinedWithPowers I P (Function.update env x t) G ∧
        HasDerivAt (fun v => evalWithPowers I P (Function.update env x v) F)
          (evalWithPowers I P (Function.update env x t) G) t

/-- `limit(a, both_sides, λx. F) = L` in the extension. -/
def LimitHoldsForAllExponents (I : FieldInterpretation 𝕜) (P : PowerExtension I) (x : String) (a F L : Expr) : Prop :=
  ∀ env : String → 𝕜,
    (∀ᶠ v in 𝓝[≠] (evalWithPowers I P env a), DefinedWithPowers I P (Function.update env x v) F) →
    DefinedWithPowers I P env L ∧
      Tendsto (fun v => evalWithPowers I P (Function.update env x v) F) (𝓝[≠] (evalWithPowers I P env a))
        (𝓝 (evalWithPowers I P env L))

/-- `int(λx. F) = λx. G` under conditions, in the extension. -/
def AntiderivativeHoldsForAllExponents (I : FieldInterpretation 𝕜) (P : PowerExtension I) (x : String) (cs : List Condition)
    (F G : Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) G) ∧
        HasDerivAt (fun v => evalWithPowers I P (Function.update env x v) G)
          (evalWithPowers I P (Function.update env x t) F) t

/-- `SharedIntegralReductionHolds` in the extension. -/
def SharedIntegralReductionHoldsForAllExponents (I : FieldInterpretation 𝕜) (P : PowerExtension I) (x : String) (cs : List Condition)
    (F G : Expr) (ints : List (String × Expr)) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) →
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1)
          (evalWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x t) i.2) t) →
          (∀ i ∈ ints, ∀ᶠ v in 𝓝 t,
            DefinedWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) i.2) ∧
          (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => evalWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G)
              (evalWithPowers I P (Function.update env x t) F) t

/-- `int(λx. F) = λx. G[h := int(λx. H_h)(x)]` under conditions, in the
extension (as `ReductionHolds`). -/
def ReductionHoldsForAllExponents (I : FieldInterpretation 𝕜) (P : PowerExtension I) (x : String) (cs : List Condition)
    (F G : Expr) (ints : List (String × Expr)) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) →
      (∀ i ∈ ints, ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1) (evalWithPowers I P (Function.update env x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => evalWithPowers I P (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G)
              (evalWithPowers I P (Function.update env x t) F) t

/-- The point at which the antiderivative of hole `h` is read (as `substitutedValueAt`). -/
def substitutedValueAtWithPowers (I : FieldInterpretation 𝕜) (P : PowerExtension I) (env : String → 𝕜) (subs : List (String × Expr))
    (x : String) (h : String) (v : 𝕜) : 𝕜 :=
  match subs.lookup h with
  | some g => evalWithPowers I P (Function.update env x v) g
  | none => v

/-- The assignment at `v` for a rule with substitutions (as `assignmentWithSubstitutedIntegralValues`). -/
def assignmentWithSubstitutedIntegralValuesWithPowers (I : FieldInterpretation 𝕜) (P : PowerExtension I) (env : String → 𝕜) (holes : List String)
    (subs : List (String × Expr)) (Φ : String → 𝕜 → 𝕜) (x : String) (v : 𝕜) : String → 𝕜 :=
  Function.update (fun n => if n ∈ holes then Φ n (substitutedValueAtWithPowers I P env subs x n v) else env n) x v

/-- `int(λx. F) = λx. G[h := int(λx. H_h)(g_h)]` under conditions, in the
extension (as `SubstitutionHolds`). -/
def SubstitutionHoldsForAllExponents (I : FieldInterpretation 𝕜) (P : PowerExtension I) (x : String) (cs : List Condition)
    (F G : Expr) (ints subs : List (String × Expr)) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) →
      (∀ i ∈ ints, (∀ᶠ v in 𝓝 t, ∀ g, subs.lookup i.1 = some g →
          DefinedWithPowers I P (Function.update env x v) g) ∧
        ∀ᶠ u in 𝓝 (substitutedValueAtWithPowers I P env subs x i.1 t), DefinedWithPowers I P (Function.update env x u) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1)
          (evalWithPowers I P (Function.update env x (substitutedValueAtWithPowers I P env subs x i.1 t)) i.2)
          (substitutedValueAtWithPowers I P env subs x i.1 t)) →
          (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env (ints.map (·.1)) subs Φ x v) G) ∧
            HasDerivAt (fun v => evalWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env (ints.map (·.1)) subs Φ x v) G)
              (evalWithPowers I P (Function.update env x t) F) t

end Statements

/-- The statement of a calculus rule in a domain under the extension
`fractional_powers/1`. -/
def _root_.OSR.Calculus.CalculusRule.HoldsForAllExponents (r : CalculusRule) : Domain → Prop
  | .real => match r.shape with
    | .deriv => DerivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real r.x r.conditions r.body r.result
    | .limit => LimitHoldsForAllExponents FieldInterpretation.real PowerExtension.real r.x r.point r.body r.result
    | .antideriv =>
      AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real r.x r.conditions r.body r.result
    | .antiderivRec =>
      ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real r.x r.conditions r.body r.result r.integrals
    | .antiderivSubst =>
      SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real r.x r.conditions r.body r.result
        r.integrals r.substs
    | .antiderivShared =>
      SharedIntegralReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real r.x r.conditions r.body r.result
        r.integrals
  | .complex => match r.shape with
    | .deriv => DerivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex r.x r.conditions r.body r.result
    | .limit => LimitHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex r.x r.point r.body r.result
    | .antideriv =>
      AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex r.x r.conditions r.body r.result
    | .antiderivRec =>
      ReductionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex r.x r.conditions r.body r.result
        r.integrals
    | .antiderivSubst =>
      SubstitutionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex r.x r.conditions r.body r.result
        r.integrals r.substs
    | .antiderivShared =>
      SharedIntegralReductionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex r.x r.conditions r.body r.result
        r.integrals
  | .boolean => False

end OSR.FractionalPower
