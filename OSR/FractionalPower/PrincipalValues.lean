module

public import OSR.HeadSemantics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-!
# Roots of constants with their principal values

`CalculusRule.HoldsForAllExponents` and `CalculusRule.HoldsForAllExponentsWithHeads` say nothing over ℂ where a
radicand is a negative real, not even for a constant radicand.  `CalculusRule.HoldsWithPrincipalValues` and
`CalculusRule.HoldsWithPrincipalValuesWithHeads` give the root of a constant its principal value at every number,
as Mathlib and OpenMath do: `√(-4) = 2 i`.  Only a radicand that varies with the bound variable stays off its cut.

* `hasValueOffCuts_iff` says which points are left out: the integrand has a value there, and one of
  its roots and non-integer powers that vary (`Expr.varyingPowers`) is on its cut.
* `holdsWithPrincipalValues_of_holdsForAllExponents` and `…WithHeads` derive the new statement from the old one if
  the integrand and the conditions have no root and no non-integer power of a constant other than a positive
  integer (`CalculusRule.hasNoConstantBases`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {α : Type} [Field α]

/-! ## Values, and the points where a root jumps

A root or a non-integer power of a complex number has its principal value at every number
(except `0 ^ p`): `√(-4) = 2 i`.  As a function of the radicand it jumps at the negative
reals, so it has no derivative there.  A radicand that varies with the bound variable must therefore stay
off the cut, and a constant radicand need not.

`HasValueOffCuts I P V varying env e` says both: `e` has a value, and every radicand and every base of a
non-integer power in `e` that mentions one of the variables `varying` is off its cut.  With `varying = []`
it says only that `e` has a value; a condition on the parameters is read so. -/

/-- Where a root and a power have a value, for a constant base.  (`FieldInterpretation.rootDefined` and
`PowerExtension.powDefined` say where they have a value and do not jump as the base varies.) -/
structure PrincipalDomain (α : Type) where
  root : α → α → Prop
  pow : α → α → Prop

/-- Over ℂ the principal square root has a value at every number, and the principal power at every base
other than 0. -/
def PrincipalDomain.complex : PrincipalDomain ℂ where
  root _ n := intValue? n = some 2
  pow u _ := u ≠ 0

/-- `e` mentions one of the variables `varying`. -/
def _root_.OSR.Expr.variesWith (varying : List String) (e : Expr) : Bool :=
  e.varList.any varying.contains

mutual
/-- `e` has a value, and its radicands that vary with `varying` are off their cuts. -/
def HasValueOffCuts (I : FieldInterpretation α) (P : PowerExtension I) (V : PrincipalDomain α) (varying : List String) (env : String → α) :
    Expr → Prop
  | .var _ => True
  | .int _ => True
  | .const _ => True
  | .app1 .tan a => HasValueOffCuts I P V varying env a ∧ I.tanDefined (evalWithPowers I P env a)
  | .app1 .arctan a => HasValueOffCuts I P V varying env a ∧ I.arctanDefined (evalWithPowers I P env a)
  | .app1 .ln a => HasValueOffCuts I P V varying env a ∧ I.lnDefined (evalWithPowers I P env a)
  | .app1 .exp a => HasValueOffCuts I P V varying env a
  | .app1 .neg a => HasValueOffCuts I P V varying env a
  | .app1 .sin a => HasValueOffCuts I P V varying env a
  | .app1 .cos a => HasValueOffCuts I P V varying env a
  | .app1 o a => HasValueOffCuts I P V varying env a ∧ I.fnDefined o (evalWithPowers I P env a)
  | .app2 .div a b => HasValueOffCuts I P V varying env a ∧ HasValueOffCuts I P V varying env b ∧
      evalWithPowers I P env b ≠ 0
  | .app2 .root a b => HasValueOffCuts I P V varying env a ∧ HasValueOffCuts I P V varying env b ∧
      (match a.variesWith varying with
        | true => I.rootDefined (evalWithPowers I P env a) (evalWithPowers I P env b)
        | false => V.root (evalWithPowers I P env a) (evalWithPowers I P env b))
  | .app2 .add a b => HasValueOffCuts I P V varying env a ∧ HasValueOffCuts I P V varying env b
  | .app2 .sub a b => HasValueOffCuts I P V varying env a ∧ HasValueOffCuts I P V varying env b
  | .app2 .mul a b => HasValueOffCuts I P V varying env a ∧ HasValueOffCuts I P V varying env b
  | .pow a e => HasValueOffCuts I P V varying env a ∧ HasValueOffCuts I P V varying env e ∧
      ((e.closed = true ∧ ∃ n, I.toInt? (evalWithPowers I P env e) = some n ∧ (n < 0 → evalWithPowers I P env a ≠ 0)) ∨
        (match a.variesWith varying with
          | true => P.powDefined (evalWithPowers I P env a) (evalWithPowers I P env e)
          | false => V.pow (evalWithPowers I P env a) (evalWithPowers I P env e)))
  | .nil | .cons _ _ => False
  | .head s as => ArgumentsHaveValuesOffCuts I P V varying env as ∧ I.ext.headDefined s (evalArgumentsWithPowers I P env as)
  | .fn f as => ArgumentsHaveValuesOffCuts I P V varying env as ∧ I.ext.fnDefined f (evalArgumentsWithPowers I P env as)
  | .bind s x bs as => ArgumentsHaveValuesOffCuts I P V varying env as ∧ DefinedSomewhere I env x bs ∧
      I.ext.bindDefined s (evalBodiesAsFunctions I env x bs) (evalArgumentsWithPowers I P env as)

/-- `HasValueOffCuts` for every element of an argument list. -/
def ArgumentsHaveValuesOffCuts (I : FieldInterpretation α) (P : PowerExtension I) (V : PrincipalDomain α) (varying : List String)
    (env : String → α) : Expr → Prop
  | .nil => True
  | .cons a as => HasValueOffCuts I P V varying env a ∧ ArgumentsHaveValuesOffCuts I P V varying env as
  | _ => False
end

/-- `ConditionHoldsWithPowers` with principal values: the terms of a condition are constants, so their
roots have a value at negative reals too.  The functions that a predicate is about are read as in
`ConditionHoldsWithPowers`. -/
def ConditionHoldsWithPrincipalValues (I : FieldInterpretation α) (P : PowerExtension I) (V : PrincipalDomain α) (env : String → α) : Condition → Prop
  | .ne a b => HasValueOffCuts I P V [] env a ∧ HasValueOffCuts I P V [] env b ∧ evalWithPowers I P env a ≠ evalWithPowers I P env b
  | .gt a b => HasValueOffCuts I P V [] env a ∧ HasValueOffCuts I P V [] env b ∧ I.lt (evalWithPowers I P env b) (evalWithPowers I P env a)
  | .eq a b => HasValueOffCuts I P V [] env a ∧ HasValueOffCuts I P V [] env b ∧ evalWithPowers I P env a = evalWithPowers I P env b
  | .int a => HasValueOffCuts I P V [] env a ∧ ∃ n, I.toInt? (evalWithPowers I P env a) = some n
  | .ge a b => HasValueOffCuts I P V [] env a ∧ HasValueOffCuts I P V [] env b ∧
      (I.lt (evalWithPowers I P env b) (evalWithPowers I P env a) ∨ evalWithPowers I P env a = evalWithPowers I P env b)
  | .or c d => ConditionHoldsWithPrincipalValues I P V env c ∨ ConditionHoldsWithPrincipalValues I P V env d
  | .nint a => HasValueOffCuts I P V [] env a ∧ ¬ ∃ n, I.toInt? (evalWithPowers I P env a) = some n
  | .rat a => HasValueOffCuts I P V [] env a ∧ ∃ q : ℚ, evalWithPowers I P env a = (q : α)
  | .nrat a => HasValueOffCuts I P V [] env a ∧ ¬ ∃ q : ℚ, evalWithPowers I P env a = (q : α)
  | .defined a => HasValueOffCuts I P V [] env a
  | .pred s x b a => ArgumentsHaveValuesOffCuts I P V [] env a ∧ DefinedSomewhereWithPowers I P env x b ∧
      I.ext.pred s (evalBodiesAsFunctionsWithPowers I P env x b) (evalArgumentsWithPowers I P env a)

section StatementsWithDomain

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)

/-- The statement of a rule for the integrand (or the pattern) `F`, where `D env e` says that `e` is in its
domain and `C env c` that a condition holds. -/
def _root_.OSR.Calculus.CalculusRule.HoldsOnDomain (r : CalculusRule) (D : (String → 𝕜) → Expr → Prop)
    (C : (String → 𝕜) → Condition → Prop) (F : Expr) : Prop :=
  match r.shape with
  | .deriv => ∀ env : String → 𝕜, (∀ c ∈ r.conditions, C env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, D (Function.update env r.x v) F) →
        D (Function.update env r.x t) r.result ∧
          HasDerivAt (fun v => evalWithPowers I P (Function.update env r.x v) F)
            (evalWithPowers I P (Function.update env r.x t) r.result) t
  | .limit => ∀ env : String → 𝕜,
      (∀ᶠ v in 𝓝[≠] (evalWithPowers I P env r.point), D (Function.update env r.x v) F) →
        D env r.result ∧
          Tendsto (fun v => evalWithPowers I P (Function.update env r.x v) F) (𝓝[≠] (evalWithPowers I P env r.point))
            (𝓝 (evalWithPowers I P env r.result))
  | .antideriv => ∀ env : String → 𝕜, (∀ c ∈ r.conditions, C env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, D (Function.update env r.x v) F) →
        (∀ᶠ v in 𝓝 t, D (Function.update env r.x v) r.result) ∧
          HasDerivAt (fun v => evalWithPowers I P (Function.update env r.x v) r.result)
            (evalWithPowers I P (Function.update env r.x t) F) t
  | .antiderivRec => ∀ env : String → 𝕜, (∀ c ∈ r.conditions, C env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, D (Function.update env r.x v) F) →
        (∀ i ∈ r.integrals, ∀ᶠ v in 𝓝 t, D (Function.update env r.x v) i.2) ∧
        ∀ Φ : String → 𝕜 → 𝕜,
          (∀ i ∈ r.integrals, HasDerivAt (Φ i.1) (evalWithPowers I P (Function.update env r.x t) i.2) t) →
            (∀ᶠ v in 𝓝 t, D (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result) ∧
              HasDerivAt (fun v => evalWithPowers I P (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result)
                (evalWithPowers I P (Function.update env r.x t) F) t
  | .antiderivSubst => ∀ env : String → 𝕜, (∀ c ∈ r.conditions, C env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, D (Function.update env r.x v) F) →
        (∀ i ∈ r.integrals, (∀ᶠ v in 𝓝 t, ∀ g, r.substs.lookup i.1 = some g →
            D (Function.update env r.x v) g) ∧
          ∀ᶠ u in 𝓝 (substitutedValueAtWithPowers I P env r.substs r.x i.1 t), D (Function.update env r.x u) i.2) ∧
        ∀ Φ : String → 𝕜 → 𝕜,
          (∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
            (evalWithPowers I P (Function.update env r.x (substitutedValueAtWithPowers I P env r.substs r.x i.1 t)) i.2)
            (substitutedValueAtWithPowers I P env r.substs r.x i.1 t)) →
            (∀ᶠ v in 𝓝 t, D (assignmentWithSubstitutedIntegralValuesWithPowers I P env (r.integrals.map (·.1)) r.substs Φ r.x v) r.result) ∧
              HasDerivAt (fun v => evalWithPowers I P
                  (assignmentWithSubstitutedIntegralValuesWithPowers I P env (r.integrals.map (·.1)) r.substs Φ r.x v) r.result)
                (evalWithPowers I P (Function.update env r.x t) F) t
  | .antiderivShared => ∀ env : String → 𝕜, (∀ c ∈ r.conditions, C env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, D (Function.update env r.x v) F) →
        ∀ Φ : String → 𝕜 → 𝕜,
          (∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
            (evalWithPowers I P (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x t) i.2) t) →
            (∀ i ∈ r.integrals, ∀ᶠ v in 𝓝 t,
              D (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) i.2) ∧
            (∀ᶠ v in 𝓝 t, D (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result) ∧
              HasDerivAt (fun v => evalWithPowers I P (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x v) r.result)
                (evalWithPowers I P (Function.update env r.x t) F) t

end StatementsWithDomain

/-- The variables that vary in a rule: the bound variable and the holes of the residual integrals. -/
def _root_.OSR.Calculus.CalculusRule.varyingVariables (r : CalculusRule) : List String :=
  r.x :: r.residualIntegralHoles

/-- `CalculusRule.HoldsOffBranchCutsWithPowers` for a domain `D` of expressions and a reading `C` of
conditions: off the branch cuts `es`, which are thin, and away from the excluded points, which are isolated. -/
def _root_.OSR.Calculus.CalculusRule.HoldsOnDomainOffBranchCuts {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CalculusRule)
    (I : FieldInterpretation 𝕜) (P : PowerExtension I) (D : (String → 𝕜) → Expr → Prop)
    (C : (String → 𝕜) → Condition → Prop) (es : List Expr) : Prop :=
  (es ≠ [] → ∀ env : String → 𝕜, (∀ c ∈ r.conditions, C env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, D (Function.update env r.x v) r.body) →
      ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, D (Function.update env r.x v) (undefinedOnBranchCutsOf r.body es)) ∧
  (∀ env : String → 𝕜, (∀ c ∈ r.conditions, C env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, D (Function.update env r.x v) (undefinedOnBranchCutsOf r.body es)) →
      ∀ e ∈ r.excluded, ∀ᶠ v in 𝓝[≠] t, D (Function.update env r.x v) e ∧
        evalWithPowers I P (Function.update env r.x v) e ≠ 0) ∧
  r.HoldsOnDomain I P D C (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body es) r.excluded)

/-- **The statement of a rule over ℂ, with the principal value of every root of a constant.**  A constant
radicand may be any number, and a radicand that varies stays off its cut (`HasValueOffCuts`).  Over ℝ nothing
changes: `√(-4)` has no value. -/
def _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValuesWithHeads (hs : List HeadSemantics) (r : CalculusRule) : Domain → Prop
  | .complex => AllHeadsHaveMeaning HeadSemantics.complex hs ∧
      ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs →
        r.HoldsOnDomainOffBranchCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (HasValueOffCuts _ (PowerExtension.complexWithHeads E) .complex r.varyingVariables)
          (ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex) r.offCutComplex
  | d => r.HoldsForAllExponentsWithHeads hs d

/-- `CalculusRule.HoldsWithPrincipalValuesWithHeads` for a rule without heads. -/
def _root_.OSR.Calculus.CalculusRule.HoldsWithPrincipalValues (r : CalculusRule) : Domain → Prop
  | .complex => r.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex
      (HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex r.varyingVariables)
      (ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex) r.body
  | d => r.HoldsForAllExponents d

/-! ## Laws -/

/-- A positive integer. -/
def _root_.OSR.Expr.isPositiveInteger : Expr → Bool
  | .int k => 0 < k
  | _ => false

/-- An integer, or a sum, difference, product, or negative of integers. -/
def _root_.OSR.Expr.isIntegerTerm : Expr → Bool
  | .int _ => true
  | .app1 .neg a => a.isIntegerTerm
  | .app2 .add a b | .app2 .sub a b | .app2 .mul a b => a.isIntegerTerm && b.isIntegerTerm
  | _ => false

/-- Every radicand and every base of a non-integer power in the expression varies, or is a positive integer. -/
def _root_.OSR.Expr.hasNoConstantBases (varying : List String) : Expr → Bool
  | .var _ | .int _ | .const _ | .nil => true
  | .app1 _ a | .head _ a | .fn _ a | .bind _ _ _ a => a.hasNoConstantBases varying
  | .app2 .root a b => a.hasNoConstantBases varying && b.hasNoConstantBases varying &&
      (a.variesWith varying || a.isPositiveInteger)
  | .app2 _ a b | .cons a b => a.hasNoConstantBases varying && b.hasNoConstantBases varying
  | .pow a e => a.hasNoConstantBases varying && e.hasNoConstantBases varying &&
      (a.variesWith varying || a.isPositiveInteger || e.isIntegerTerm)

/-- `Expr.hasNoConstantBases` for the terms of a condition. -/
def _root_.OSR.Condition.hasNoConstantBases : Condition → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b => a.hasNoConstantBases [] && b.hasNoConstantBases []
  | .int a | .nint a | .rat a | .nrat a | .defined a | .pred _ _ _ a => a.hasNoConstantBases []
  | .or c d => c.hasNoConstantBases && d.hasNoConstantBases

section Values

variable {I : FieldInterpretation α} {P : PowerExtension I} {V : PrincipalDomain α}

/-- What relates the two domains of roots and powers. -/
structure PrincipalValueLaws (I : FieldInterpretation α) (P : PowerExtension I) (V : PrincipalDomain α) : Prop where
  root : ∀ u n, I.rootDefined u n → V.root u n
  pow : ∀ u p, P.powDefined u p → V.pow u p
  pow_int : ∀ u (k : ℤ), V.pow u k → P.powDefined u k
  root_of_pos : ∀ (k : ℤ) n, 0 < k → V.root k n → I.rootDefined k n
  pow_of_pos : ∀ (k : ℤ) p, 0 < k → P.powDefined k p

theorem intCast_mem_slitPlane {k : ℤ} (h : 0 < k) : (k : ℂ) ∈ Complex.slitPlane :=
  Or.inl (by simpa using h)

theorem PrincipalValueLaws.complex : PrincipalValueLaws FieldInterpretation.complex PowerExtension.complex .complex where
  root _ _ h := h.1
  pow _ _ h := h.elim Complex.slitPlane_ne_zero (·.1)
  pow_int _ k h := Or.inr ⟨h, k, rfl⟩
  root_of_pos _ _ hk h := ⟨h, Or.inl (intCast_mem_slitPlane hk)⟩
  pow_of_pos _ _ hk := Or.inl (intCast_mem_slitPlane hk)

theorem PrincipalValueLaws.complexWithHeads (E : HeadInterpretation ℂ) :
    PrincipalValueLaws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex :=
  ⟨complex.root, complex.pow, complex.pow_int, complex.root_of_pos, complex.pow_of_pos⟩

theorem exists_evalWithPowers_eq_intCast {env : String → α} : ∀ {e : Expr}, e.isIntegerTerm = true →
    ∃ k : ℤ, evalWithPowers I P env e = k
  | .int k, _ => ⟨k, by simp [evalWithPowers]⟩
  | .app1 .neg a, h => by
    obtain ⟨k, hk⟩ := exists_evalWithPowers_eq_intCast (env := env) (e := a) h
    exact ⟨-k, by simp [evalWithPowers, hk]⟩
  | .app2 .add a b, h => by
    simp only [Expr.isIntegerTerm, Bool.and_eq_true] at h
    obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro (exists_evalWithPowers_eq_intCast (env := env) h.1) (exists_evalWithPowers_eq_intCast (env := env) h.2)
    exact ⟨k + l, by simp [evalWithPowers, hk, hl]⟩
  | .app2 .sub a b, h => by
    simp only [Expr.isIntegerTerm, Bool.and_eq_true] at h
    obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro (exists_evalWithPowers_eq_intCast (env := env) h.1) (exists_evalWithPowers_eq_intCast (env := env) h.2)
    exact ⟨k - l, by simp [evalWithPowers, hk, hl]⟩
  | .app2 .mul a b, h => by
    simp only [Expr.isIntegerTerm, Bool.and_eq_true] at h
    obtain ⟨⟨k, hk⟩, l, hl⟩ := And.intro (exists_evalWithPowers_eq_intCast (env := env) h.1) (exists_evalWithPowers_eq_intCast (env := env) h.2)
    exact ⟨k * l, by simp [evalWithPowers, hk, hl]⟩

theorem exists_pos_of_isPositiveInteger {env : String → α} {e : Expr} (h : e.isPositiveInteger = true) :
    ∃ k : ℤ, 0 < k ∧ evalWithPowers I P env e = k := by
  cases e <;> simp only [Expr.isPositiveInteger, Bool.false_eq_true] at h
  exact ⟨_, of_decide_eq_true h, by simp [evalWithPowers]⟩

/-- Off all cuts, an expression has its principal value. -/
theorem hasValueOffCuts_of_definedWithPowers_and (L : PrincipalValueLaws I P V) (varying : List String)
    (env : String → α) (e : Expr) :
    (DefinedWithPowers I P env e → HasValueOffCuts I P V varying env e) ∧
      (DefinedArgumentsWithPowers I P env e → ArgumentsHaveValuesOffCuts I P V varying env e) := by
  induction e with
  | var | int | const | nil => simp [DefinedWithPowers, HasValueOffCuts, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]
  | app1 o a ih =>
    refine ⟨?_, by simp [DefinedArgumentsWithPowers]⟩
    cases o <;> simp only [DefinedWithPowers, HasValueOffCuts] <;> first | exact ih.1 | exact And.imp_left ih.1
  | app2 o a b iha ihb =>
    refine ⟨?_, by simp [DefinedArgumentsWithPowers]⟩
    cases o with
    | root =>
      simp only [DefinedWithPowers, HasValueOffCuts]
      refine fun h => ⟨iha.1 h.1, ihb.1 h.2.1, ?_⟩
      cases a.variesWith varying
      · exact L.root _ _ h.2.2
      · exact h.2.2
    | _ =>
      simp only [DefinedWithPowers, HasValueOffCuts]
      first | exact And.imp iha.1 ihb.1 | exact And.imp iha.1 (And.imp_left ihb.1)
  | pow a e iha ihe =>
    refine ⟨?_, by simp [DefinedArgumentsWithPowers]⟩
    simp only [DefinedWithPowers, HasValueOffCuts]
    refine fun h => ⟨iha.1 h.1, ihe.1 h.2.1, h.2.2.imp_right fun h => ?_⟩
    cases a.variesWith varying
    · exact L.pow _ _ h
    · exact h
  | cons a r iha ihr =>
    exact ⟨by simp [DefinedWithPowers], by
      simp only [DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]; exact And.imp iha.1 ihr.2⟩
  | head s a ih | fn s a ih =>
    exact ⟨by simp only [DefinedWithPowers, HasValueOffCuts]; exact And.imp_left ih.2, by simp [DefinedArgumentsWithPowers]⟩
  | bind s x b a _ ih =>
    exact ⟨by simp only [DefinedWithPowers, HasValueOffCuts]; exact And.imp_left ih.2, by simp [DefinedArgumentsWithPowers]⟩

theorem hasValueOffCuts_of_definedWithPowers (L : PrincipalValueLaws I P V) (varying : List String)
    {env : String → α} {e : Expr} (h : DefinedWithPowers I P env e) : HasValueOffCuts I P V varying env e :=
  (hasValueOffCuts_of_definedWithPowers_and L varying env e).1 h

/-- Without roots and non-integer powers of constants the two domains agree. -/
theorem definedWithPowers_of_hasValueOffCuts_and (L : PrincipalValueLaws I P V) (varying : List String)
    (env : String → α) (e : Expr) : e.hasNoConstantBases varying = true →
    (HasValueOffCuts I P V varying env e → DefinedWithPowers I P env e) ∧
      (ArgumentsHaveValuesOffCuts I P V varying env e → DefinedArgumentsWithPowers I P env e) := by
  induction e with
  | var | int | const | nil => simp [DefinedWithPowers, HasValueOffCuts, DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]
  | app1 o a ih =>
    intro hb
    have ih := ih hb
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases o <;> simp only [DefinedWithPowers, HasValueOffCuts] <;> first | exact ih.1 | exact And.imp_left ih.1
  | app2 o a b iha ihb =>
    intro hb
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases o with
    | root =>
      simp only [Expr.hasNoConstantBases, Bool.and_eq_true, Bool.or_eq_true] at hb
      simp only [DefinedWithPowers, HasValueOffCuts]
      refine fun h => ⟨(iha hb.1.1).1 h.1, (ihb hb.1.2).1 h.2.1, ?_⟩
      have h2 := h.2.2
      cases hv : a.variesWith varying
      · obtain ⟨k, hk, e⟩ := exists_pos_of_isPositiveInteger (I := I) (P := P) (env := env) (hb.2.resolve_left (by simp [hv]))
        simp only [hv] at h2
        rw [e] at h2 ⊢
        exact L.root_of_pos k _ hk h2
      · simpa only [hv] using h2
    | _ =>
      simp only [Expr.hasNoConstantBases, Bool.and_eq_true] at hb
      simp only [DefinedWithPowers, HasValueOffCuts]
      first
        | exact And.imp (iha hb.1).1 (ihb hb.2).1
        | exact And.imp (iha hb.1).1 (And.imp_left (ihb hb.2).1)
  | pow a e iha ihe =>
    intro hb
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    simp only [Expr.hasNoConstantBases, Bool.and_eq_true, Bool.or_eq_true] at hb
    simp only [DefinedWithPowers, HasValueOffCuts]
    refine fun h => ⟨(iha hb.1.1).1 h.1, (ihe hb.1.2).1 h.2.1, h.2.2.imp_right fun h2 => ?_⟩
    cases hv : a.variesWith varying
    · simp only [hv] at h2
      rcases hb.2 with h3 | h3
      · obtain ⟨k, hk, e⟩ := exists_pos_of_isPositiveInteger (I := I) (P := P) (env := env) (h3.resolve_left (by simp [hv]))
        rw [e]
        exact L.pow_of_pos k _ hk
      · obtain ⟨k, e⟩ := exists_evalWithPowers_eq_intCast (I := I) (P := P) (env := env) h3
        rw [e] at h2 ⊢
        exact L.pow_int _ k h2
    · simpa only [hv] using h2
  | cons a r iha ihr =>
    intro hb
    simp only [Expr.hasNoConstantBases, Bool.and_eq_true] at hb
    exact ⟨by simp [HasValueOffCuts], by
      simp only [DefinedArgumentsWithPowers, ArgumentsHaveValuesOffCuts]; exact And.imp (iha hb.1).1 (ihr hb.2).2⟩
  | head s a ih | fn s a ih =>
    intro hb
    exact ⟨by simp only [DefinedWithPowers, HasValueOffCuts]; exact And.imp_left (ih hb).2, by simp [ArgumentsHaveValuesOffCuts]⟩
  | bind s x b a _ ih =>
    intro hb
    exact ⟨by simp only [DefinedWithPowers, HasValueOffCuts]; exact And.imp_left (ih hb).2, by simp [ArgumentsHaveValuesOffCuts]⟩

theorem definedWithPowers_of_hasValueOffCuts (L : PrincipalValueLaws I P V) {varying : List String}
    {env : String → α} {e : Expr} (hb : e.hasNoConstantBases varying = true) (h : HasValueOffCuts I P V varying env e) :
    DefinedWithPowers I P env e :=
  (definedWithPowers_of_hasValueOffCuts_and L varying env e hb).1 h

theorem conditionHoldsWithPowers_of_principalValues (L : PrincipalValueLaws I P V) {env : String → α} :
    ∀ {c : Condition}, c.hasNoConstantBases = true → ConditionHoldsWithPrincipalValues I P V env c →
      ConditionHoldsWithPowers I P env c
  | .or _ _, hb, h => by
    simp only [Condition.hasNoConstantBases, Bool.and_eq_true] at hb
    exact h.imp (conditionHoldsWithPowers_of_principalValues L hb.1) (conditionHoldsWithPowers_of_principalValues L hb.2)
  | .ne _ _, hb, h | .gt _ _, hb, h | .eq _ _, hb, h | .ge _ _, hb, h => by
    simp only [Condition.hasNoConstantBases, Bool.and_eq_true] at hb
    exact ⟨definedWithPowers_of_hasValueOffCuts L hb.1 h.1, definedWithPowers_of_hasValueOffCuts L hb.2 h.2.1, h.2.2⟩
  | .int _, hb, h | .nint _, hb, h | .rat _, hb, h | .nrat _, hb, h =>
    ⟨definedWithPowers_of_hasValueOffCuts L hb h.1, h.2⟩
  | .defined _, hb, h => definedWithPowers_of_hasValueOffCuts L hb h
  | .pred _ _ _ a, hb, h => ⟨(definedWithPowers_of_hasValueOffCuts_and L [] env a hb).2 h.1, h.2⟩

/-- The roots and powers in the expression whose base varies. -/
def _root_.OSR.Expr.varyingPowers (varying : List String) : Expr → List Expr
  | .var _ | .int _ | .const _ | .nil => []
  | .app1 _ a | .head _ a | .fn _ a | .bind _ _ _ a => a.varyingPowers varying
  | .app2 o a b => (if o = .root ∧ a.variesWith varying = true then [.app2 .root a b] else []) ++
      (a.varyingPowers varying ++ b.varyingPowers varying)
  | .pow a e => (if a.variesWith varying = true then [.pow a e] else []) ++
      (a.varyingPowers varying ++ e.varyingPowers varying)
  | .cons a b => a.varyingPowers varying ++ b.varyingPowers varying

/-- The base of a root or power is off the cut, or the exponent is an integer. -/
def IsOffCut (I : FieldInterpretation α) (P : PowerExtension I) (env : String → α) : Expr → Prop
  | .app2 .root a b => I.rootDefined (evalWithPowers I P env a) (evalWithPowers I P env b)
  | .pow a e => (e.closed = true ∧ ∃ n, I.toInt? (evalWithPowers I P env e) = some n ∧ (n < 0 → evalWithPowers I P env a ≠ 0)) ∨
      P.powDefined (evalWithPowers I P env a) (evalWithPowers I P env e)
  | _ => True

private theorem and_iff_values_and_off_cuts {A A' B B' Q : Prop} : ((A ∧ A') ∧ (B ∧ B') ∧ Q) ↔ (A ∧ B ∧ Q) ∧ (A' ∧ B') := by tauto

private theorem and_iff_value_and_off_cut {A A' B B' S V : Prop} (h : S → V) :
    ((A ∧ A') ∧ (B ∧ B') ∧ S) ↔ (A ∧ B ∧ V) ∧ (S ∧ A' ∧ B') := by tauto

theorem hasValueOffCuts_iff_and (L : PrincipalValueLaws I P V) (varying : List String) (env : String → α) (e : Expr) :
    (HasValueOffCuts I P V varying env e ↔
      HasValueOffCuts I P V [] env e ∧ ∀ q ∈ e.varyingPowers varying, IsOffCut I P env q) ∧
    (ArgumentsHaveValuesOffCuts I P V varying env e ↔
      ArgumentsHaveValuesOffCuts I P V [] env e ∧ ∀ q ∈ e.varyingPowers varying, IsOffCut I P env q) := by
  have h0 : ∀ a : Expr, a.variesWith [] = false := fun a => by simp [Expr.variesWith]
  induction e with
  | var | int | const | nil => simp [HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.varyingPowers]
  | app1 o a ih =>
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases o <;> simp only [HasValueOffCuts, Expr.varyingPowers, ih.1] <;> exact and_right_comm
  | app2 o a b iha ihb =>
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    cases o with
    | root =>
      simp only [HasValueOffCuts, Expr.varyingPowers, iha.1, ihb.1, h0, true_and, List.mem_append, or_imp, forall_and]
      cases a.variesWith varying
      · simp only [Bool.false_eq_true, ite_false, List.not_mem_nil, false_imp_iff, implies_true, true_and]
        exact and_iff_values_and_off_cuts
      · simp only [ite_true, List.mem_singleton, forall_eq]
        exact and_iff_value_and_off_cut (L.root _ _)
    | div =>
      simp only [HasValueOffCuts, Expr.varyingPowers, iha.1, ihb.1, reduceCtorEq, false_and, ite_false,
        List.nil_append, List.mem_append, or_imp, forall_and]
      exact and_iff_values_and_off_cuts
    | _ =>
      simp only [HasValueOffCuts, Expr.varyingPowers, iha.1, ihb.1, reduceCtorEq, false_and, ite_false,
        List.nil_append, List.mem_append, or_imp, forall_and]
      exact and_and_and_comm
  | pow a e iha ihe =>
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    simp only [HasValueOffCuts, Expr.varyingPowers, iha.1, ihe.1, h0, List.mem_append, or_imp, forall_and]
    cases a.variesWith varying
    · simp only [Bool.false_eq_true, ite_false, List.not_mem_nil, false_imp_iff, implies_true, true_and]
      exact and_iff_values_and_off_cuts
    · simp only [ite_true, List.mem_singleton, forall_eq]
      exact and_iff_value_and_off_cut (Or.imp_right (L.pow _ _))
  | cons a r iha ihr =>
    refine ⟨by simp [HasValueOffCuts], ?_⟩
    simp only [ArgumentsHaveValuesOffCuts, Expr.varyingPowers, iha.1, ihr.2, List.mem_append, or_imp, forall_and]
    exact and_and_and_comm
  | head s a ih | fn s a ih =>
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    simp only [HasValueOffCuts, Expr.varyingPowers, ih.2]; exact and_right_comm
  | bind s x b a _ ih =>
    refine ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩
    simp only [HasValueOffCuts, Expr.varyingPowers, ih.2]; exact and_right_comm

/-- **What is left out.**  `HasValueOffCuts` says that `e` has a value, and that the roots and powers in it whose
base varies are off their cuts. -/
theorem hasValueOffCuts_iff (L : PrincipalValueLaws I P V) {varying : List String} {env : String → α} {e : Expr} :
    HasValueOffCuts I P V varying env e ↔
      HasValueOffCuts I P V [] env e ∧ ∀ q ∈ e.varyingPowers varying, IsOffCut I P env q :=
  (hasValueOffCuts_iff_and L varying env e).1

end Values

/-! ## The new statement and the old one -/

section Transfer

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The expressions of which a rule says that they are in their domain. -/
def _root_.OSR.Calculus.CalculusRule.claimedExpressions (r : CalculusRule) : List Expr :=
  r.result :: (r.integrals.map (·.2) ++ r.substs.map (·.2))

theorem mem_of_lookup_eq_some {h : String} {g : Expr} : ∀ {l : List (String × Expr)}, l.lookup h = some g → g ∈ l.map (·.2)
  | (k, e) :: l, hl => by
    rw [List.lookup_cons] at hl
    split at hl
    · simp [Option.some.inj hl]
    · exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some hl)

/-- A statement stays true for a smaller domain of the integrand, fewer parameters, and a larger domain of the
expressions that it claims. -/
theorem holdsOnDomain_mono {r : CalculusRule} {D D' : (String → 𝕜) → Expr → Prop} {C C' : (String → 𝕜) → Condition → Prop}
    {F : Expr} (hF : ∀ env, D' env F → D env F) (hC : ∀ c ∈ r.conditions, ∀ env, C' env c → C env c)
    (hD : ∀ e ∈ r.claimedExpressions, ∀ env, D env e → D' env e) (h : r.HoldsOnDomain I P D C F) :
    r.HoldsOnDomain I P D' C' F := by
  have hG := hD _ (List.mem_cons_self ..)
  have hI : ∀ i ∈ r.integrals, ∀ env, D env i.2 → D' env i.2 := fun i hi =>
    hD _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hi)))
  have hS : ∀ {h g}, r.substs.lookup h = some g → ∀ env, D env g → D' env g := fun hl =>
    hD _ (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_of_lookup_eq_some hl)))
  unfold CalculusRule.HoldsOnDomain at h ⊢
  cases hs : r.shape <;> simp only [hs] at h ⊢
  · intro env hc t ht
    exact (h env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => hF _)).imp_left (hG _)
  · intro env ht
    exact (h env (ht.mono fun _ => hF _)).imp_left (hG _)
  · intro env hc t ht
    exact (h env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => hF _)).imp_left fun h => h.mono fun _ => hG _
  · intro env hc t ht
    obtain ⟨h1, h2⟩ := h env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => hF _)
    exact ⟨fun i hi => (h1 i hi).mono fun _ => hI i hi _, fun Φ hΦ => (h2 Φ hΦ).imp_left fun h => h.mono fun _ => hG _⟩
  · intro env hc t ht
    obtain ⟨h1, h2⟩ := h env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => hF _)
    exact ⟨fun i hi => ⟨(h1 i hi).1.mono fun _ h g hg => hS hg _ (h g hg), (h1 i hi).2.mono fun _ => hI i hi _⟩,
      fun Φ hΦ => (h2 Φ hΦ).imp_left fun h => h.mono fun _ => hG _⟩
  · intro env hc t ht Φ hΦ
    obtain ⟨h1, h2, h3⟩ := h env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => hF _) Φ hΦ
    exact ⟨fun i hi => (h1 i hi).mono fun _ => hI i hi _, h2.mono fun _ => hG _, h3⟩

/-- `holdsOnDomain_mono` for a rule that leaves out branch cuts and points. -/
theorem holdsOnDomainOffBranchCuts_mono {r : CalculusRule} {D D' : (String → 𝕜) → Expr → Prop}
    {C C' : (String → 𝕜) → Condition → Prop} {es : List Expr} (hF : ∀ env, D' env r.body → D env r.body)
    (hcut : ∀ env, D env (undefinedOnBranchCutsOf r.body es) ↔ D' env (undefinedOnBranchCutsOf r.body es))
    (hzero : ∀ env, D' env (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body es) r.excluded) →
      D env (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body es) r.excluded))
    (hex : ∀ e ∈ r.excluded, ∀ env, D env e → D' env e)
    (hC : ∀ c ∈ r.conditions, ∀ env, C' env c → C env c)
    (hD : ∀ e ∈ r.claimedExpressions, ∀ env, D env e → D' env e) (h : r.HoldsOnDomainOffBranchCuts I P D C es) :
    r.HoldsOnDomainOffBranchCuts I P D' C' es := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun hn env hc t ht => ?_, fun env hc t ht e he => ?_, holdsOnDomain_mono hzero hC hD h3⟩
  · exact (h1 hn env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => hF _)).mono fun _ h =>
      h.mono fun _ => (hcut _).1
  · exact (h2 env (fun c hm => hC c hm _ (hc c hm)) t (ht.mono fun _ => (hcut _).2) e he).mono fun _ =>
      And.imp_left (hex e he _)

theorem holdsForIntegrandWithPowers_iff {r : CalculusRule} {F : Expr} : r.HoldsForIntegrandWithPowers I P F ↔
    r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) F := by
  unfold CalculusRule.HoldsForIntegrandWithPowers CalculusRule.HoldsOnDomain
  cases r.shape <;> exact Iff.rfl

/-- The old statement has the shape of the new one: only the domains of expressions and conditions differ. -/
theorem holdsOffBranchCutsWithPowers_iff {r : CalculusRule} {es : List Expr} :
    r.HoldsOffBranchCutsWithPowers I P (BranchCutsAreThin I P) es ↔
      r.HoldsOnDomainOffBranchCuts I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) es := by
  have main : ∀ r' : CalculusRule, r'.HoldsAwayFromExcludedPointsWithPowers I P ↔
      (∀ env : String → 𝕜, (∀ c ∈ r'.conditions, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
        (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env r'.x v) r'.body) →
          ∀ e ∈ r'.excluded, ∀ᶠ v in 𝓝[≠] t, DefinedWithPowers I P (Function.update env r'.x v) e ∧
            evalWithPowers I P (Function.update env r'.x v) e ≠ 0) ∧
      r'.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) (undefinedAtZerosOf r'.body r'.excluded) := by
    intro r'
    unfold CalculusRule.HoldsAwayFromExcludedPointsWithPowers
    cases hx : r'.excluded with
    | nil => simp [undefinedAtZerosOf, holdsForIntegrandWithPowers_iff]
    | cons e es => simp only [holdsForIntegrandWithPowers_iff]; exact Iff.rfl
  cases es with
  | nil => exact (main r).trans (by simp [CalculusRule.HoldsOnDomainOffBranchCuts, undefinedOnBranchCutsOf])
  | cons e es =>
    exact (and_congr_right fun _ => main (r.awayFromBranchCuts (e :: es))).trans
      (and_congr_left fun _ => ⟨fun h _ => h, fun h => h (by simp)⟩)

/-- The integrand, what the rule leaves out, and the conditions have no root and no non-integer power of a
constant, except of a positive integer. -/
def _root_.OSR.Calculus.CalculusRule.hasNoConstantBases (r : CalculusRule) : Bool :=
  r.conditions.all Condition.hasNoConstantBases && r.body.hasNoConstantBases r.varyingVariables &&
    r.offCutComplex.all (fun e => e.hasNoConstantBases r.varyingVariables && e.variesWith r.varyingVariables) &&
    r.excluded.all (Expr.hasNoConstantBases r.varyingVariables)

/-- The same for the result and the residual integrals too. -/
def _root_.OSR.Calculus.CalculusRule.hasNoConstantBasesAnywhere (r : CalculusRule) : Bool :=
  r.hasNoConstantBases && r.claimedExpressions.all (Expr.hasNoConstantBases r.varyingVariables)

theorem hasNoConstantBases_undefinedOnBranchCutsOf {varying : List String} {F : Expr} (hF : F.hasNoConstantBases varying = true) :
    ∀ {es : List Expr}, (es.all fun e => e.hasNoConstantBases varying && e.variesWith varying) = true →
      (undefinedOnBranchCutsOf F es).hasNoConstantBases varying = true
  | [], _ => hF
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [undefinedOnBranchCutsOf, Expr.hasNoConstantBases, h.1, hasNoConstantBases_undefinedOnBranchCutsOf hF h.2]

theorem hasNoConstantBases_undefinedAtZerosOf {varying : List String} {F : Expr} (hF : F.hasNoConstantBases varying = true) :
    ∀ {es : List Expr}, es.all (Expr.hasNoConstantBases varying) = true →
      (undefinedAtZerosOf F es).hasNoConstantBases varying = true
  | [], _ => hF
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [undefinedAtZerosOf, Expr.hasNoConstantBases, h.1, hasNoConstantBases_undefinedAtZerosOf hF h.2]

theorem conditionHoldsWithPrincipalValues_of_withPowers {V : PrincipalDomain 𝕜} (L : PrincipalValueLaws I P V)
    {env : String → 𝕜} : ∀ {c : Condition}, ConditionHoldsWithPowers I P env c → ConditionHoldsWithPrincipalValues I P V env c
  | .or _ _, h => h.imp (conditionHoldsWithPrincipalValues_of_withPowers L) (conditionHoldsWithPrincipalValues_of_withPowers L)
  | .ne _ _, h | .gt _ _, h | .eq _ _, h | .ge _ _, h =>
    ⟨hasValueOffCuts_of_definedWithPowers L _ h.1, hasValueOffCuts_of_definedWithPowers L _ h.2.1, h.2.2⟩
  | .int _, h | .nint _, h | .rat _, h | .nrat _, h => ⟨hasValueOffCuts_of_definedWithPowers L _ h.1, h.2⟩
  | .defined _, h => hasValueOffCuts_of_definedWithPowers L _ h
  | .pred _ _ _ a, h => ⟨(hasValueOffCuts_of_definedWithPowers_and L [] env a).2 h.1, h.2⟩

/-- **The new statement from the old one.** -/
theorem holdsWithPrincipalValuesWithHeads_of_holdsForAllExponentsWithHeads {r : CalculusRule} {hs : List HeadSemantics}
    (hb : r.hasNoConstantBases = true) (h : r.HoldsForAllExponentsWithHeads hs .complex) :
    r.HoldsWithPrincipalValuesWithHeads hs .complex := by
  simp only [CalculusRule.hasNoConstantBases, Bool.and_eq_true, List.all_eq_true (p := Condition.hasNoConstantBases)] at hb
  obtain ⟨⟨⟨hC, hF⟩, hes⟩, hex⟩ := hb
  refine ⟨h.1, fun E hE => ?_⟩
  have L := PrincipalValueLaws.complexWithHeads E
  have hcut := hasNoConstantBases_undefinedOnBranchCutsOf hF hes
  exact holdsOnDomainOffBranchCuts_mono (fun _ => definedWithPowers_of_hasValueOffCuts L hF)
    (fun _ => ⟨hasValueOffCuts_of_definedWithPowers L _, definedWithPowers_of_hasValueOffCuts L hcut⟩)
    (fun _ => definedWithPowers_of_hasValueOffCuts L (hasNoConstantBases_undefinedAtZerosOf hcut hex))
    (fun _ _ _ => hasValueOffCuts_of_definedWithPowers L _)
    (fun c hm _ => conditionHoldsWithPowers_of_principalValues L (hC c hm))
    (fun _ _ _ => hasValueOffCuts_of_definedWithPowers L _) (holdsOffBranchCutsWithPowers_iff.1 (h.2 E hE))

/-- **The old statement from the new one.**  So a refutation of the old one refutes the new one. -/
theorem holdsForAllExponentsWithHeads_of_holdsWithPrincipalValuesWithHeads {r : CalculusRule} {hs : List HeadSemantics}
    (hb : r.hasNoConstantBasesAnywhere = true) (h : r.HoldsWithPrincipalValuesWithHeads hs .complex) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  simp only [CalculusRule.hasNoConstantBasesAnywhere, CalculusRule.hasNoConstantBases, Bool.and_eq_true] at hb
  obtain ⟨⟨⟨⟨-, hF⟩, hes⟩, hex⟩, hG⟩ := hb
  refine ⟨h.1, fun E hE => holdsOffBranchCutsWithPowers_iff.2 ?_⟩
  have L := PrincipalValueLaws.complexWithHeads E
  have hcut := hasNoConstantBases_undefinedOnBranchCutsOf hF hes
  exact holdsOnDomainOffBranchCuts_mono (fun _ => hasValueOffCuts_of_definedWithPowers L _)
    (fun _ => ⟨definedWithPowers_of_hasValueOffCuts L hcut, hasValueOffCuts_of_definedWithPowers L _⟩)
    (fun _ => hasValueOffCuts_of_definedWithPowers L _)
    (fun e he _ => definedWithPowers_of_hasValueOffCuts L (List.all_eq_true.1 hex e he))
    (fun _ _ _ => conditionHoldsWithPrincipalValues_of_withPowers L)
    (fun e he _ => definedWithPowers_of_hasValueOffCuts L (List.all_eq_true.1 hG e he)) (h.2 E hE)

theorem holdsForAllExponents_complex_iff {r : CalculusRule} : r.HoldsForAllExponents .complex ↔
    r.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex (DefinedWithPowers _ PowerExtension.complex)
      (ConditionHoldsWithPowers _ PowerExtension.complex) r.body := by
  unfold CalculusRule.HoldsForAllExponents CalculusRule.HoldsOnDomain
  cases r.shape <;> exact Iff.rfl

theorem holdsWithPrincipalValues_of_holdsForAllExponents {r : CalculusRule} (hb : r.hasNoConstantBases = true)
    (h : r.HoldsForAllExponents .complex) : r.HoldsWithPrincipalValues .complex := by
  simp only [CalculusRule.hasNoConstantBases, Bool.and_eq_true, List.all_eq_true (p := Condition.hasNoConstantBases)] at hb
  have L := PrincipalValueLaws.complex
  exact holdsOnDomain_mono (fun _ => definedWithPowers_of_hasValueOffCuts L hb.1.1.2)
    (fun c hm _ => conditionHoldsWithPowers_of_principalValues L (hb.1.1.1 c hm))
    (fun _ _ _ => hasValueOffCuts_of_definedWithPowers L _) (holdsForAllExponents_complex_iff.1 h)

theorem holdsForAllExponents_of_holdsWithPrincipalValues {r : CalculusRule} (hb : r.hasNoConstantBasesAnywhere = true)
    (h : r.HoldsWithPrincipalValues .complex) : r.HoldsForAllExponents .complex := by
  simp only [CalculusRule.hasNoConstantBasesAnywhere, CalculusRule.hasNoConstantBases, Bool.and_eq_true] at hb
  have L := PrincipalValueLaws.complex
  exact holdsForAllExponents_complex_iff.2 (holdsOnDomain_mono (fun _ => hasValueOffCuts_of_definedWithPowers L _)
    (fun _ _ _ => conditionHoldsWithPrincipalValues_of_withPowers L)
    (fun e he _ => definedWithPowers_of_hasValueOffCuts L (List.all_eq_true.1 hb.2 e he)) h)

end Transfer

end OSR.FractionalPower
