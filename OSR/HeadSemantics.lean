module

public import OSR.FractionalPower.Semantics

@[expose] public section

/-!
# Head semantics (core v2)

The core gives no meaning to the open constructors of core v2: a head
(`Expr.head`, `Expr.bind`, `Cond.pred`) and a function metavariable
(`Expr.fn`) are read through the open part `FieldInterpretation.ext`.  A head's meaning is
given by its own module under `OSR/Heads/` as a `HeadSemantics`; a rule that uses
heads is stated with `CalculusRule.HoldsForIntegerExponentsWithHeads hs r d` (or `CalculusRule.HoldsForAllExponentsWithHeads` in the
extension `fractional_powers/1`):

* the heads `hs` are **supported** in the domain: each has a meaning there,
  and no symbol is listed twice (`Supported`);
* for **every** open part `E` that gives the listed heads their meaning
  (`Ext.Admits`), the v1 statement holds in the interpretation with `E`.
  Function metavariables and every unlisted symbol are arbitrary in `E`, so
  a rule about `F_[x]` holds for every function `F`.

Some `E` always admits supported heads (`exists_admits_of_allHeadsHaveMeaning`), so the universal
statement is never vacuously true.  The exporter refuses `Holds`/`HoldsForAllExponents`
proofs (and their negations) for a rule that uses a core v2 constructor: such
a rule must be stated with `HoldsForIntegerExponentsWithHeads`/`HoldsForAllExponentsWithHeads`, whose head list it checks
against the rule's head symbols.
-/

namespace OSR

variable {α : Type}

/-- The meaning of one head in one domain. -/
inductive HeadMeaning (α : Type) where
  /-- A function of values (`Expr.head`): value and domain. -/
  | point (val : List α → α) (dom : List α → Prop)
  /-- A function of functions and values (`Expr.bind`): the value sees the
  functions, the domain also where they are defined. -/
  | binder (val : List (α → α) → List α → α) (dom : List (PartialFunction α) → List α → Prop)
  /-- A predicate (`Condition.pred`). -/
  | predicate (holds : List (PartialFunction α) → List α → Prop)

/-- A head's meaning, in its own module.  `none` in a domain means the head
has no interpretation there: a rule using it is unsupported in that domain. -/
structure HeadSemantics where
  sym : OpenMathSymbol
  real : Option (HeadMeaning ℝ) := none
  complex : Option (HeadMeaning ℂ) := none

/-- `E` gives the symbol `s` the meaning `m`. -/
def HeadInterpretation.GivesMeaning (E : HeadInterpretation α) (s : OpenMathSymbol) : HeadMeaning α → Prop
  | .point v d => ∀ xs, E.head s xs = v xs ∧ (E.headDefined s xs ↔ d xs)
  | .binder v d => (∀ fs xs, E.bind s fs xs = v fs xs) ∧
      ∀ ps xs, (E.bindDefined s ps xs ↔ d ps xs)
  | .predicate p => ∀ fs xs, E.pred s fs xs ↔ p fs xs

/-- Every listed head has a meaning in the domain (`sel` picks it), and no
symbol is listed twice. -/
def AllHeadsHaveMeaning (sel : HeadSemantics → Option (HeadMeaning α)) (hs : List HeadSemantics) : Prop :=
  (hs.map (·.sym)).Nodup ∧ ∀ h ∈ hs, (sel h).isSome

/-- `E` gives every listed head its registered meaning. -/
def HeadInterpretation.Admits (E : HeadInterpretation α) (sel : HeadSemantics → Option (HeadMeaning α)) (hs : List HeadSemantics) : Prop :=
  ∀ h ∈ hs, ∀ m, sel h = some m → E.GivesMeaning h.sym m

/-- The meaning listed for a symbol (the first one). -/
def lookupMeaning (ms : List (OpenMathSymbol × HeadMeaning α)) (s : OpenMathSymbol) : Option (HeadMeaning α) :=
  (ms.find? fun p => decide (p.1 = s)).map (·.2)

/-- The open part built from a list of meanings (the first one listed for a
symbol wins); everything else uninterpreted. -/
noncomputable def HeadInterpretation.ofList [Zero α] (ms : List (OpenMathSymbol × HeadMeaning α)) : HeadInterpretation α where
  head s xs := match lookupMeaning ms s with
    | some (.point v _) => v xs
    | _ => 0
  headDefined s xs := match lookupMeaning ms s with
    | some (.point _ d) => d xs
    | _ => False
  bind s fs xs := match lookupMeaning ms s with
    | some (.binder v _) => v fs xs
    | _ => 0
  bindDefined s fs xs := match lookupMeaning ms s with
    | some (.binder _ d) => d fs xs
    | _ => False
  pred s fs xs := match lookupMeaning ms s with
    | some (.predicate p) => p fs xs
    | _ => False
  fn _ _ := 0
  fnDefined _ _ := False

/-- **Non-vacuity.**  For supported heads some open part admits them, so a
statement `∀ E, E.Admits … → P E` is never vacuously true. -/
theorem exists_admits_of_allHeadsHaveMeaning [Zero α] (sel : HeadSemantics → Option (HeadMeaning α)) (hs : List HeadSemantics)
    (hsup : AllHeadsHaveMeaning sel hs) :
    ∃ E : HeadInterpretation α, E.Admits sel hs := by
  classical
  refine ⟨HeadInterpretation.ofList (hs.filterMap fun h => (sel h).map fun m => (h.sym, m)), ?_⟩
  intro h hh m hm
  have hlook : lookupMeaning (hs.filterMap fun h => (sel h).map fun m => (h.sym, m)) h.sym
      = some m := by
    obtain ⟨hnd, -⟩ := hsup
    induction hs with
    | nil => simp at hh
    | cons g gs ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.1 hh with rfl | hg
      · simp [hm, lookupMeaning]
      · have hne : g.sym ≠ h.sym := fun e => hnd.1 ⟨h, hg, e.symm⟩
        cases hsg : sel g with
        | none => simpa [List.filterMap_cons, hsg] using ih hg hnd.2
        | some mg =>
          have := ih hg hnd.2
          simpa [lookupMeaning, List.filterMap_cons, hsg, List.find?_cons, hne] using this
  cases m <;> simp [HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, hlook]

/-- An interpretation with the open part `E`. -/
def FieldInterpretation.withHeadInterpretation [Field α] (I : FieldInterpretation α) (E : HeadInterpretation α) : FieldInterpretation α := { I with ext := E }

namespace Calculus

open FractionalPower Filter Topology

/-! ### Excluded points

A rule may leave out points (`CalculusRule.excluded`): `∫ sin(c + d x)/(c + d x) dx` as a residual
integral has no value where `c + d x = 0`.  Its statement then has two parts:

* the excluded points are isolated (`ExcludedPointsAreIsolated`): around every point near which the
  integrand is defined, every other nearby point is claimed.  So an exclusion cannot hide a
  region, and a rule that excludes everything is false, not vacuous;
* the ordinary statement for the integrand `undefinedAtZerosOf F es`, which has the value of `F` and is
  defined where `F` is and every `e ∈ es` is defined and not `0` (`defined_undefinedAtZerosOf_iff`,
  `eval_undefinedAtZerosOf`).

With no excluded points the statement is the ordinary one, by definition. -/

/-- `F` away from the zeros of `es`: `F + 0/e₁ + 0/e₂ + …`. -/
def undefinedAtZerosOf (F : Expr) : List Expr → Expr
  | [] => F
  | e :: es => .app2 .add (undefinedAtZerosOf F es) (.app2 .div (.int 0) e)

section Away

variable [Field α]

theorem defined_undefinedAtZerosOf_iff (I : FieldInterpretation α) (env : String → α) (F : Expr) (es : List Expr) :
    Defined I env (undefinedAtZerosOf F es) ↔
      Defined I env F ∧ ∀ e ∈ es, Defined I env e ∧ eval I env e ≠ 0 := by
  induction es with
  | nil => simp [undefinedAtZerosOf]
  | cons e es ih => simp only [undefinedAtZerosOf, Defined, ih, true_and, List.forall_mem_cons]; tauto

theorem eval_undefinedAtZerosOf (I : FieldInterpretation α) (env : String → α) (F : Expr) (es : List Expr) :
    eval I env (undefinedAtZerosOf F es) = eval I env F := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [undefinedAtZerosOf, eval, ih]

theorem definedWithPowers_excludedExpressionsNonzero (I : FieldInterpretation α) (P : PowerExtension I) (env : String → α) (F : Expr)
    (es : List Expr) :
    DefinedWithPowers I P env (undefinedAtZerosOf F es) ↔
      DefinedWithPowers I P env F ∧ ∀ e ∈ es, DefinedWithPowers I P env e ∧ evalWithPowers I P env e ≠ 0 := by
  induction es with
  | nil => simp [undefinedAtZerosOf]
  | cons e es ih => simp only [undefinedAtZerosOf, DefinedWithPowers, ih, true_and, List.forall_mem_cons]; tauto

theorem evalWithPowers_excludedExpressionsNonzero (I : FieldInterpretation α) (P : PowerExtension I) (env : String → α) (F : Expr)
    (es : List Expr) : evalWithPowers I P env (undefinedAtZerosOf F es) = evalWithPowers I P env F := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [undefinedAtZerosOf, evalWithPowers, ih]

end Away

/-- The excluded points are isolated: wherever `F` is defined near `t`, at every nearby point
other than `t` each `e ∈ es` is defined and not `0`. -/
def ExcludedPointsAreIsolated {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (x : String)
    (cs : List Condition) (F : Expr) (es : List Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) →
      ∀ e ∈ es, ∀ᶠ v in 𝓝[≠] t, Defined I (Function.update env x v) e ∧
        eval I (Function.update env x v) e ≠ 0

/-- `ExcludedPointsAreIsolated` in the extension `fractional_powers/1`. -/
def ExcludedPointsAreIsolatedForAllExponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (x : String) (cs : List Condition) (F : Expr) (es : List Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) →
      ∀ e ∈ es, ∀ᶠ v in 𝓝[≠] t, DefinedWithPowers I P (Function.update env x v) e ∧
        evalWithPowers I P (Function.update env x v) e ≠ 0

/-- The statement of a rule in an interpretation, with the integrand `F` (every shape). -/
def CalculusRule.HoldsForIntegrand {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CalculusRule) (I : FieldInterpretation 𝕜)
    (F : Expr) : Prop :=
  match r.shape with
  | .deriv => DerivativeHoldsUnderConditions I r.x r.conditions F r.result
  | .limit => LimitHolds I r.x r.point F r.result
  | .antideriv => AntiderivativeHoldsUnderConditions I r.x r.conditions F r.result
  | .antiderivRec => ReductionHolds I r.x r.conditions F r.result r.integrals
  | .antiderivSubst =>
    SubstitutionHolds I r.x r.conditions F r.result r.integrals r.substs
  | .antiderivShared => SharedIntegralReductionHolds I r.x r.conditions F r.result r.integrals

/-- The statement of a rule in an interpretation: away from its excluded points, which are
isolated. -/
def CalculusRule.HoldsAwayFromExcludedPoints {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CalculusRule) (I : FieldInterpretation 𝕜) :
    Prop :=
  match r.excluded with
  | [] => r.HoldsForIntegrand I r.body
  | e :: es => ExcludedPointsAreIsolated I r.x r.conditions r.body (e :: es) ∧
      r.HoldsForIntegrand I (undefinedAtZerosOf r.body (e :: es))

/-- **The core v2 statement.**  The heads `hs` are supported in the domain,
and for every open part giving them their meaning (function metavariables and
every other symbol arbitrary), the rule holds. -/
def CalculusRule.HoldsForIntegerExponentsWithHeads (hs : List HeadSemantics) (r : CalculusRule) : Domain → Prop
  | .real => AllHeadsHaveMeaning HeadSemantics.real hs ∧
      ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs → r.HoldsAwayFromExcludedPoints (FieldInterpretation.real.withHeadInterpretation E)
  | .complex => AllHeadsHaveMeaning HeadSemantics.complex hs ∧
      ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → r.HoldsAwayFromExcludedPoints (FieldInterpretation.complex.withHeadInterpretation E)
  | .boolean => False

/-- `CalculusRule.HoldsForIntegrand` in the extension `fractional_powers/1`, in an interpretation and power
extension. -/
def CalculusRule.HoldsForIntegrandWithPowers {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CalculusRule) (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (F : Expr) : Prop :=
  match r.shape with
  | .deriv => DerivativeHoldsForAllExponents I P r.x r.conditions F r.result
  | .limit => LimitHoldsForAllExponents I P r.x r.point F r.result
  | .antideriv => AntiderivativeHoldsForAllExponents I P r.x r.conditions F r.result
  | .antiderivRec => ReductionHoldsForAllExponents I P r.x r.conditions F r.result r.integrals
  | .antiderivSubst =>
    SubstitutionHoldsForAllExponents I P r.x r.conditions F r.result r.integrals r.substs
  | .antiderivShared => SharedIntegralReductionHoldsForAllExponents I P r.x r.conditions F r.result r.integrals

/-- `CalculusRule.HoldsAwayFromExcludedPoints` in the extension `fractional_powers/1`. -/
def CalculusRule.HoldsAwayFromExcludedPointsWithPowers {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CalculusRule) (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) : Prop :=
  match r.excluded with
  | [] => r.HoldsForIntegrandWithPowers I P r.body
  | e :: es => ExcludedPointsAreIsolatedForAllExponents I P r.x r.conditions r.body (e :: es) ∧
      r.HoldsForIntegrandWithPowers I P (undefinedAtZerosOf r.body (e :: es))

/-- The real power extension, over an interpretation with an open part. -/
noncomputable def _root_.OSR.FractionalPower.PowerExtension.realWithHeads (E : HeadInterpretation ℝ) : PowerExtension (FieldInterpretation.real.withHeadInterpretation E) where
  pow u p := u ^ p
  powDefined u p := 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

/-- The complex power extension, over an interpretation with an open part. -/
noncomputable def _root_.OSR.FractionalPower.PowerExtension.complexWithHeads (E : HeadInterpretation ℂ) : PowerExtension (FieldInterpretation.complex.withHeadInterpretation E) where
  pow u p := u ^ p
  powDefined u p := u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

/-! ### Branch cuts

A result may have a function with a branch cut where the integrand has none: `ln(x)` for the
integrand `1/x`, or `PolyLog[2, c x]`.  Such a rule lists the arguments that have to stay off the
cut `(-∞, 0]`, for each domain (`CalculusRule.offCutReal`, `CalculusRule.offCutComplex`; here `x` and `1 - c x`
for both).  Its statement has two parts:

* enough is left.  Over ℂ the points left out contain no open region (`BranchCutsAreThin`).  Over ℝ, where a
  cut is an interval, some open interval is left for every choice of the parameters for which the
  integrand is defined on one (`BranchCutsLeaveAPoint`);
* the ordinary statement for the integrand `undefinedOnBranchCutsOf F es`, which has the value of `F` and is
  defined where `F` is and every `e ∈ es` is off the cut (`definedWithPowers_undefinedOnBranchCutsOf_real`,
  `definedWithPowers_undefinedOnBranchCutsOf_complex`, `evalWithPowers_undefinedOnBranchCutsOf`).

With an empty list the statement is the ordinary one, by definition. -/

/-- `F` where the expressions `es` are off the cut `(-∞, 0]`: `F + 0 e₁^(1/2) + 0 e₂^(1/2) + …`. -/
def undefinedOnBranchCutsOf (F : Expr) : List Expr → Expr
  | [] => F
  | e :: es => .app2 .add (undefinedOnBranchCutsOf F es)
      (.app2 .mul (.int 0) (.pow e (.app2 .div (.int 1) (.int 2))))

/-- Over ℂ: wherever `F` is defined near `t`, there are points arbitrarily close to `t` near which
every `e ∈ es` is off the cut. -/
def BranchCutsAreThin {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (x : String) (cs : List Condition) (F : Expr) (es : List Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) →
      ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, DefinedWithPowers I P (Function.update env x v) (undefinedOnBranchCutsOf F es)

/-- Over ℝ: if `F` is defined near some point, there is a point near which it is defined and every
`e ∈ es` is off the cut. -/
def BranchCutsLeaveAPoint {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (x : String) (cs : List Condition) (F : Expr) (es : List Expr) : Prop :=
  ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
    (∃ t, ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) →
      ∃ s, ∀ᶠ v in 𝓝 s, DefinedWithPowers I P (Function.update env x v) (undefinedOnBranchCutsOf F es)

/-- The rule for the integrand `undefinedOnBranchCutsOf r.body es`. -/
def CalculusRule.awayFromBranchCuts (r : CalculusRule) (es : List Expr) : CalculusRule := { r with body := undefinedOnBranchCutsOf r.body es }

/-- `CalculusRule.HoldsAwayFromExcludedPointsWithPowers` off the branch cuts `es`, of which `Enough` says that they leave enough. -/
def CalculusRule.HoldsOffBranchCutsWithPowers {𝕜 : Type} [NontriviallyNormedField 𝕜] (r : CalculusRule) (I : FieldInterpretation 𝕜)
    (P : PowerExtension I) (Enough : String → List Condition → Expr → List Expr → Prop) : List Expr → Prop
  | [] => r.HoldsAwayFromExcludedPointsWithPowers I P
  | e :: es => Enough r.x r.conditions r.body (e :: es) ∧ (r.awayFromBranchCuts (e :: es)).HoldsAwayFromExcludedPointsWithPowers I P

/-- **The core v2 statement in `fractional_powers/1`.** -/
def CalculusRule.HoldsForAllExponentsWithHeads (hs : List HeadSemantics) (r : CalculusRule) : Domain → Prop
  | .real => AllHeadsHaveMeaning HeadSemantics.real hs ∧
      ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs →
        r.HoldsOffBranchCutsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (BranchCutsLeaveAPoint _ (PowerExtension.realWithHeads E)) r.offCutReal
  | .complex => AllHeadsHaveMeaning HeadSemantics.complex hs ∧
      ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs →
        r.HoldsOffBranchCutsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (BranchCutsAreThin _ (PowerExtension.complexWithHeads E)) r.offCutComplex
  | .boolean => False

end Calculus

end OSR
