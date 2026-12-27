module

public import OSR.HeadSemantics

@[expose] public section

/-!
# The statement of a rule with principal values for roots and inverse functions of constants

`CalculusRule.HoldsOffAllCuts` and `CalculusRule.HoldsOffAllCutsWithHeads` say nothing over ℂ where a
radicand is a negative real, not even for a constant radicand.  `CalculusRule.HoldsForAllExponents` and
`CalculusRule.HoldsForAllExponentsWithHeads` give the root of a constant its principal value at every number,
as Mathlib and OpenMath do: `√(-4) = 2 i`.  The inverse functions of a constant have their principal values too.  Only a
radicand or an argument that varies with the bound variable stays off its cut.

`hasValueOffCuts_iff` (`PrincipalValues/VaryingPowers.lean`) says which points are left out, and
`PrincipalValues/Transfer.lean` derives the new statement from the older one.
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
it says only that `e` has a value; a condition on the parameters is read so.

The inverse functions are read in the same way.  For a constant `z` over ℂ:

| Function | Has a value | No value, though the formula gives a number |
|---|---|---|
| `ln z` | `z ≠ 0` | `z = 0`: `Complex.log 0 = 0` |
| `arctan z` | `z ≠ ± i` | `z = ± i`: `Complex.log 0 = 0` stands for one logarithm |
| `arctanh z` | `z ≠ ± 1` | `z = ± 1`: `Complex.log 0 = 0` stands for one logarithm |
| `arcsin z`, `arccos z`, `arcsinh z`, `arccosh z` | everywhere | |

`ln` has these values for a varying argument too (`FieldInterpretation.lnDefined`).  The others are the usual formulas with
Mathlib's logarithm and power (`ComplexFunctions`).  These are the values of DLMF 4.23 and 4.37, so `arctan` and `arctanh` are
odd: `arctan (-2 i)` has the real part `-π / 2`.  Mathlib's own `Complex.arctan` has the real part `π / 2` there
(`OSR/ComplexArctan.lean`). -/

/-- Where a root, a power, and a unary function have a value, for a constant base or argument.  (`FieldInterpretation.rootDefined`,
`PowerExtension.powDefined`, and `FieldInterpretation.fnDefined` say where they have a value and do not jump as it varies.) -/
structure PrincipalDomain (α : Type) where
  root : α → α → Prop
  pow : α → α → Prop
  fn : UnaryOperation → α → Prop

/-- Over ℂ the principal square root has a value at every number, and the principal power at every base
other than 0.  The inverse functions have a value everywhere, except `arctan` at `± i` and `arctanh` at `± 1`. -/
def PrincipalDomain.complex : PrincipalDomain ℂ where
  root _ n := intValue? n = some 2
  pow u _ := u ≠ 0
  fn
    | .arctan, z => 1 + z ^ 2 ≠ 0
    | .arctanh, z => 1 + z ≠ 0 ∧ 1 - z ≠ 0
    | .arcsin, _ | .arccos, _ | .arcsinh, _ | .arccosh, _ => True
    | o, z => FieldInterpretation.complex.fnDefined o z

/-- `e` mentions one of the variables `varying`. -/
def _root_.OSR.Expr.variesWith (varying : List String) (e : Expr) : Bool :=
  e.varList.any varying.contains

mutual
/-- `e` has a value, and its radicands and arguments that vary with `varying` are off their cuts. -/
def HasValueOffCuts (I : FieldInterpretation α) (P : PowerExtension I) (V : PrincipalDomain α) (varying : List String) (env : String → α) :
    Expr → Prop
  | .var _ => True
  | .int _ => True
  | .const _ => True
  | .app1 .tan a => HasValueOffCuts I P V varying env a ∧ I.tanDefined (evalWithPowers I P env a)
  | .app1 .arctan a => HasValueOffCuts I P V varying env a ∧
      (match a.variesWith varying with
        | true => I.arctanDefined (evalWithPowers I P env a)
        | false => V.fn .arctan (evalWithPowers I P env a))
  | .app1 .ln a => HasValueOffCuts I P V varying env a ∧ I.lnDefined (evalWithPowers I P env a)
  | .app1 .exp a => HasValueOffCuts I P V varying env a
  | .app1 .neg a => HasValueOffCuts I P V varying env a
  | .app1 .sin a => HasValueOffCuts I P V varying env a
  | .app1 .cos a => HasValueOffCuts I P V varying env a
  | .app1 o a => HasValueOffCuts I P V varying env a ∧
      (match a.variesWith varying with
        | true => I.fnDefined o (evalWithPowers I P env a)
        | false => V.fn o (evalWithPowers I P env a))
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

/-- The functions of `x` that a predicate is about: they have a value where `HasValueOffCuts` says so, so radicands
with `x` stay off their cuts, and constant ones have a root at negative reals too. -/
def evalBodiesOffCuts (I : FieldInterpretation α) (P : PowerExtension I) (V : PrincipalDomain α) (env : String → α) (x : String) :
    Expr → List (PartialFunction α)
  | .cons b bs => ⟨fun v => evalWithPowers I P (Function.update env x v) b,
      fun v => HasValueOffCuts I P V [x] (Function.update env x v) b⟩ :: evalBodiesOffCuts I P V env x bs
  | _ => []

/-- Each of these functions has a value somewhere. -/
def HaveValuesSomewhereOffCuts (I : FieldInterpretation α) (P : PowerExtension I) (V : PrincipalDomain α) (env : String → α) (x : String) :
    Expr → Prop
  | .nil => True
  | .cons b bs => (∃ v, HasValueOffCuts I P V [x] (Function.update env x v) b) ∧ HaveValuesSomewhereOffCuts I P V env x bs
  | _ => False

/-- `ConditionHoldsWithPowers` with principal values: the terms of a condition are constants, so their
roots have a value at negative reals too. -/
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
  | .pred s x b a => ArgumentsHaveValuesOffCuts I P V [] env a ∧ HaveValuesSomewhereOffCuts I P V env x b ∧
      I.ext.pred s (evalBodiesOffCuts I P V env x b) (evalArgumentsWithPowers I P env a)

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

/-- **The statement of a rule over ℂ, with the principal value of every root and inverse function of a constant.**
A constant radicand or argument may be any number, and one that varies stays off its cut (`HasValueOffCuts`).  Over ℝ nothing
changes: `√(-4)` has no value. -/
def _root_.OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads (hs : List HeadSemantics) (r : CalculusRule) : Domain → Prop
  | .complex => AllHeadsHaveMeaning HeadSemantics.complex hs ∧
      ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs →
        r.HoldsOnDomainOffBranchCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (HasValueOffCuts _ (PowerExtension.complexWithHeads E) .complex r.varyingVariables)
          (ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex) r.offCutComplex
  | d => r.HoldsOffAllCutsWithHeads hs d

/-- `CalculusRule.HoldsForAllExponentsWithHeads` for a rule without heads. -/
def _root_.OSR.Calculus.CalculusRule.HoldsForAllExponents (r : CalculusRule) : Domain → Prop
  | .complex => r.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex
      (HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex r.varyingVariables)
      (ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex) r.body
  | d => r.HoldsOffAllCuts d

end OSR.FractionalPower
