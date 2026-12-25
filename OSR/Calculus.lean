module

public import OSR.Core.Calculus
public import OSR.Rule
import Mathlib.Data.String.Basic

@[expose] public section

/-!
# Calculus

Migration of `OpenSymbolicRules/Calculus` at commit
`eb9eb87aa7ffcd6dd7da055fa6b6d87f35f840da`: 29 of its 32 rules (the other 3
lack differentiability premises and use the invented `osr#Apply`).
v0.1 `FreeQ` becomes an independence
constraint (`CalculusRule.independent`); the v0.1 power rule is refuted
(`derivPow_counterexample`).  This module holds the rule shapes, their statements and the
reference rewriter; the rules, their proofs and the catalogue are in `OSR.Calculus.Catalog`.

A calculus rule has one of three shapes, with `F`, `G`, `L` field expressions:

* `diff(λx. F) ⟶ λx. G` (`calculus1#diff`, `fns1#lambda`): wherever `F` is
  defined on a neighbourhood of `t`, the function `v ↦ F[x := v]` has
  derivative `G[x := t]` at `t` (`HasDerivAt`), and `G` is defined there;
* `limit(a, both_sides, λx. F) ⟶ L` (`limit1#limit`, `limit1#both_sides`):
  `F[x := v]` tends to `L` as `v` tends to `a` with `v ≠ a` (`Tendsto` along
  `𝓝[≠] a`), and `L` is defined;
* `int(λx. F) ⟶ λx. G` (`calculus1#int`, `fns1#lambda`): wherever `F` is
  defined on a neighbourhood of `t`, so is `G`, and `v ↦ G[x := v]` has
  derivative `F[x := t]` at `t`: `G` is an antiderivative of `F` on the
  interior of the domain of `F`.  The Calculus catalogue has no rule of this
  shape; the migrated RUBI rules are in `OSR.Integration`.

`x` is the only variable of `F` and `G`, so instantiating a rule only renames
the bound variable (`derivativeHolds_of_match`, `limitHolds_of_match`, `antiderivativeHolds_of_match`).
-/

namespace OSR.Calculus

open OSR Filter Topology

/-! ## Statements -/

section Statements

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `diff(λx. F) = λx. G` in the interpretation `I`. -/
def DerivativeHolds (I : FieldInterpretation 𝕜) (x : String) (F G : Expr) : Prop :=
  ∀ (env : String → 𝕜) (t : 𝕜),
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      Defined I (Function.update env x t) G ∧
        HasDerivAt (fun v => eval I (Function.update env x v) F)
          (eval I (Function.update env x t) G) t

/-- `DerivativeHolds` under conditions on the metavariables (a strengthened
derivative rule): for every assignment satisfying them. -/
def DerivativeHoldsUnderConditions (I : FieldInterpretation 𝕜) (x : String) (cs : List Condition) (F G : Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      Defined I (Function.update env x t) G ∧
        HasDerivAt (fun v => eval I (Function.update env x v) F)
          (eval I (Function.update env x t) G) t

theorem derivativeHoldsUnderConditions_nil {I : FieldInterpretation 𝕜} {x : String} {F G : Expr} :
    DerivativeHoldsUnderConditions I x [] F G ↔ DerivativeHolds I x F G :=
  ⟨fun h env t => h env (by simp) t, fun h env _ t => h env t⟩

/-- `limit(a, both_sides, λx. F) = L` in the interpretation `I`. -/
def LimitHolds (I : FieldInterpretation 𝕜) (x : String) (a F L : Expr) : Prop :=
  ∀ env : String → 𝕜,
    (∀ᶠ v in 𝓝[≠] (eval I env a), Defined I (Function.update env x v) F) →
    Defined I env L ∧
      Tendsto (fun v => eval I (Function.update env x v) F) (𝓝[≠] (eval I env a))
        (𝓝 (eval I env L))

/-- `int(λx. F) = λx. G` in the interpretation `I`: wherever `F` is defined on
a neighbourhood of `t`, `G` is defined on a neighbourhood of `t` and has
derivative `F[x := t]` there.  Requiring `G` on a neighbourhood, not only at
`t`, keeps Lean's totalized values out of the derivative. -/
def AntiderivativeHolds (I : FieldInterpretation 𝕜) (x : String) (F G : Expr) : Prop :=
  ∀ (env : String → 𝕜) (t : 𝕜),
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) G) ∧
        HasDerivAt (fun v => eval I (Function.update env x v) G)
          (eval I (Function.update env x t) F) t

/-- `int(λx. F) = λx. G` under conditions on the metavariables. -/
def AntiderivativeHoldsUnderConditions (I : FieldInterpretation 𝕜) (x : String) (cs : List Condition) (F G : Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) G) ∧
        HasDerivAt (fun v => eval I (Function.update env x v) G)
          (eval I (Function.update env x t) F) t

theorem antiderivativeHoldsUnderConditions_nil {I : FieldInterpretation 𝕜} {x : String} {F G : Expr} :
    AntiderivativeHoldsUnderConditions I x [] F G ↔ AntiderivativeHolds I x F G :=
  ⟨fun h env t => h env (by simp) t, fun h env _ t => h env t⟩

/-- The assignment at `v` for a recursive rule: the bound variable is `v`, each
hole is the value at `v` of the chosen antiderivative `Φ h`. -/
def assignmentWithIntegralValues (env : String → 𝕜) (holes : List String) (Φ : String → 𝕜 → 𝕜) (x : String)
    (v : 𝕜) : String → 𝕜 :=
  Function.update (fun n => if n ∈ holes then Φ n v else env n) x v

/-- The point at which the antiderivative of hole `h` is read: the
substitution `g` of `h` at `v`, or `v` itself. -/
def substitutedValueAt (I : FieldInterpretation 𝕜) (env : String → 𝕜) (subs : List (String × Expr)) (x : String)
    (h : String) (v : 𝕜) : 𝕜 :=
  match subs.lookup h with
  | some g => eval I (Function.update env x v) g
  | none => v

/-- The assignment at `v` for a rule with substitutions: the bound variable is
`v`, each hole `h` is the value of `Φ h` at `substitutedValueAt … h v`. -/
def assignmentWithSubstitutedIntegralValues (I : FieldInterpretation 𝕜) (env : String → 𝕜) (holes : List String)
    (subs : List (String × Expr)) (Φ : String → 𝕜 → 𝕜) (x : String) (v : 𝕜) : String → 𝕜 :=
  Function.update (fun n => if n ∈ holes then Φ n (substitutedValueAt I env subs x n v) else env n) x v

/-- `int(λx. F) = λx. G[h := int(λx. H_h)(g_h)]` under conditions (v0.1
`Substitution`): wherever `F` is defined near `t`, each substitution `g_h` is
defined near `t` and `H_h` is defined near `g_h(t)`, and for **every** choice
of functions `Φ h` with derivative `H_h` at `g_h(t)`, `G` with the holes read
as `Φ h ∘ g_h` is defined near `t` and has derivative `F` at `t`.  A hole
without substitution is read at the bound variable, as in
`ReductionHolds`. -/
def SubstitutionHolds (I : FieldInterpretation 𝕜) (x : String) (cs : List Condition) (F G : Expr)
    (ints subs : List (String × Expr)) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      (∀ i ∈ ints, (∀ᶠ v in 𝓝 t, ∀ g, subs.lookup i.1 = some g →
          Defined I (Function.update env x v) g) ∧
        ∀ᶠ u in 𝓝 (substitutedValueAt I env subs x i.1 t), Defined I (Function.update env x u) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1)
          (eval I (Function.update env x (substitutedValueAt I env subs x i.1 t)) i.2)
          (substitutedValueAt I env subs x i.1 t)) →
          (∀ᶠ v in 𝓝 t, Defined I (assignmentWithSubstitutedIntegralValues I env (ints.map (·.1)) subs Φ x v) G) ∧
            HasDerivAt (fun v => eval I (assignmentWithSubstitutedIntegralValues I env (ints.map (·.1)) subs Φ x v) G)
              (eval I (Function.update env x t) F) t

/-- A rule with substitutions is refuted by a point near which the integrand
is defined while a residual integrand is not defined at its substitution. -/
theorem not_substitutionHolds_of_residual_integrand_undefined {I : FieldInterpretation 𝕜} {x : String} {cs : List Condition}
    {F G : Expr} {ints subs : List (String × Expr)} (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, c.Holds I env) (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F)
    (hH : ∃ i ∈ ints,
      ¬ Defined I (Function.update env x (substitutedValueAt I env subs x i.1 t)) i.2) :
    ¬ SubstitutionHolds I x cs F G ints subs := by
  intro h
  obtain ⟨i, hi, hn⟩ := hH
  exact hn ((h env hc t hF).1 i hi).2.self_of_nhds

/-- A rule with substitutions is refuted by a point near which the integrand
is defined and a choice of antiderivatives for which the result is undefined
there. -/
theorem not_substitutionHolds_of_result_undefined {I : FieldInterpretation 𝕜} {x : String} {cs : List Condition}
    {F G : Expr} {ints subs : List (String × Expr)} (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, c.Holds I env) (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F)
    (Φ : String → 𝕜 → 𝕜)
    (hΦ : ∀ i ∈ ints, HasDerivAt (Φ i.1)
      (eval I (Function.update env x (substitutedValueAt I env subs x i.1 t)) i.2)
      (substitutedValueAt I env subs x i.1 t))
    (hG : ¬ Defined I (assignmentWithSubstitutedIntegralValues I env (ints.map (·.1)) subs Φ x t) G) :
    ¬ SubstitutionHolds I x cs F G ints subs :=
  fun h => hG ((h env hc t hF).2 Φ hΦ).1.self_of_nhds

/-- `int(λx. F) = λx. G[h := int(λx. H_h)(x)]` where an integrand `H_h` may
use earlier holes.  Wherever `F` is defined near `t`, for **every** choice of
functions `Φ h` whose derivative at `t` is `H_h` read with the holes as `Φ`:
every `H_h` is defined near `t` (a definedness obligation, here inside the
choice because `H_h` depends on it), and `G` with the holes read as `Φ` is
defined near `t` and has derivative `F` at `t`.  Such choices always exist
(a derivative is prescribed at one point only), so the statement is never
vacuous. -/
def SharedIntegralReductionHolds (I : FieldInterpretation 𝕜) (x : String) (cs : List Condition) (F G : Expr)
    (ints : List (String × Expr)) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1) (eval I (assignmentWithIntegralValues env (ints.map (·.1)) Φ x t) i.2) t) →
          (∀ i ∈ ints, ∀ᶠ v in 𝓝 t, Defined I (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) i.2) ∧
          (∀ᶠ v in 𝓝 t, Defined I (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => eval I (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G)
              (eval I (Function.update env x t) F) t

/-- `int(λx. F) = λx. G[h := int(λx. H_h)(x)]` under conditions: wherever `F` is
defined near `t`, every residual integrand `H_h` is defined near `t`, and for
**every** choice of functions `Φ h` with derivative `H_h` at `t`, `G` with the
holes read as `Φ h` is defined near `t` and has derivative `F` at `t`.  So
whatever antiderivatives a consumer later finds for the residual integrals,
the result is an antiderivative of `F`. -/
def ReductionHolds (I : FieldInterpretation 𝕜) (x : String) (cs : List Condition) (F G : Expr)
    (ints : List (String × Expr)) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      (∀ i ∈ ints, ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) i.2) ∧
      ∀ Φ : String → 𝕜 → 𝕜,
        (∀ i ∈ ints, HasDerivAt (Φ i.1) (eval I (Function.update env x t) i.2) t) →
          (∀ᶠ v in 𝓝 t, Defined I (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G) ∧
            HasDerivAt (fun v => eval I (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G)
              (eval I (Function.update env x t) F) t

/-- A recursive rule is refuted by a point near which the integrand is
defined while a residual integrand is not. -/
theorem not_reductionHolds_of_residual_integrand_undefined {I : FieldInterpretation 𝕜} {x : String} {cs : List Condition}
    {F G : Expr} {ints : List (String × Expr)} (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, c.Holds I env) (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F)
    (hH : ∃ i ∈ ints, ¬ Defined I (Function.update env x t) i.2) :
    ¬ ReductionHolds I x cs F G ints := by
  intro h
  obtain ⟨i, hi, hn⟩ := hH
  exact hn ((h env hc t hF).1 i hi).self_of_nhds

/-- A recursive rule is refuted by a point near which the integrand is
defined and a choice of antiderivatives at that point for which the result is
undefined there. -/
theorem not_reductionHolds_of_result_undefined {I : FieldInterpretation 𝕜} {x : String} {cs : List Condition}
    {F G : Expr} {ints : List (String × Expr)} (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, c.Holds I env) (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F)
    (Φ : String → 𝕜 → 𝕜)
    (hΦ : ∀ i ∈ ints, HasDerivAt (Φ i.1) (eval I (Function.update env x t) i.2) t)
    (hG : ¬ Defined I (assignmentWithIntegralValues env (ints.map (·.1)) Φ x t) G) :
    ¬ ReductionHolds I x cs F G ints :=
  fun h => hG ((h env hc t hF).2 Φ hΦ).1.self_of_nhds

/-- A point near which the integrand is defined, at which the candidate
antiderivative is not, refutes an antiderivative statement. -/
theorem not_antiderivativeHolds_of_result_undefined {I : FieldInterpretation 𝕜} {x : String} {F G : Expr} (env : String → 𝕜)
    (t : 𝕜) (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F)
    (hG : ¬ Defined I (Function.update env x t) G) : ¬ AntiderivativeHolds I x F G :=
  fun h => hG (h env t hF).1.self_of_nhds

/-- The conditional form of `not_antiderivativeHolds_of_result_undefined`. -/
theorem not_antiderivativeHoldsUnderConditions_of_result_not_defined {I : FieldInterpretation 𝕜} {x : String} {cs : List Condition} {F G : Expr}
    (env : String → 𝕜) (t : 𝕜) (hc : ∀ c ∈ cs, c.Holds I env)
    (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F)
    (hG : ¬ Defined I (Function.update env x t) G) : ¬ AntiderivativeHoldsUnderConditions I x cs F G :=
  fun h => hG (h env hc t hF).1.self_of_nhds

end Statements

/-- The certified statement of a calculus rule in a domain. -/
def CalculusRule.Holds (r : CalculusRule) : Domain → Prop
  | .real => match r.shape with
    | .deriv => DerivativeHoldsUnderConditions FieldInterpretation.real r.x r.conditions r.body r.result
    | .limit => LimitHolds FieldInterpretation.real r.x r.point r.body r.result
    | .antideriv => AntiderivativeHoldsUnderConditions FieldInterpretation.real r.x r.conditions r.body r.result
    | .antiderivRec =>
      ReductionHolds FieldInterpretation.real r.x r.conditions r.body r.result r.integrals
    | .antiderivSubst =>
      SubstitutionHolds FieldInterpretation.real r.x r.conditions r.body r.result r.integrals r.substs
    | .antiderivShared =>
      SharedIntegralReductionHolds FieldInterpretation.real r.x r.conditions r.body r.result r.integrals
  | .complex => match r.shape with
    | .deriv => DerivativeHoldsUnderConditions FieldInterpretation.complex r.x r.conditions r.body r.result
    | .limit => LimitHolds FieldInterpretation.complex r.x r.point r.body r.result
    | .antideriv => AntiderivativeHoldsUnderConditions FieldInterpretation.complex r.x r.conditions r.body r.result
    | .antiderivRec =>
      ReductionHolds FieldInterpretation.complex r.x r.conditions r.body r.result r.integrals
    | .antiderivSubst =>
      SubstitutionHolds FieldInterpretation.complex r.x r.conditions r.body r.result r.integrals r.substs
    | .antiderivShared =>
      SharedIntegralReductionHolds FieldInterpretation.complex r.x r.conditions r.body r.result r.integrals
  | .boolean => False

/-- The statement of a rule in an interpretation. -/
def CalculusRule.HoldsIn {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CalculusRule) (I : FieldInterpretation 𝕜) : Prop :=
  match r.shape with
  | .deriv => DerivativeHoldsUnderConditions I r.x r.conditions r.body r.result
  | .limit => LimitHolds I r.x r.point r.body r.result
  | .antideriv => AntiderivativeHoldsUnderConditions I r.x r.conditions r.body r.result
  | .antiderivRec => ReductionHolds I r.x r.conditions r.body r.result r.integrals
  | .antiderivSubst =>
    SubstitutionHolds I r.x r.conditions r.body r.result r.integrals r.substs
  | .antiderivShared => SharedIntegralReductionHolds I r.x r.conditions r.body r.result r.integrals

theorem holdsIn_real_of_holds {r : CalculusRule} (h : r.Holds .real) : r.HoldsIn FieldInterpretation.real := by
  unfold CalculusRule.HoldsIn; unfold CalculusRule.Holds at h; exact h

theorem holdsIn_complex_of_holds {r : CalculusRule} (h : r.Holds .complex) : r.HoldsIn FieldInterpretation.complex := by
  unfold CalculusRule.HoldsIn; unfold CalculusRule.Holds at h; exact h

end OSR.Calculus
