module

public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
public import Lean.Meta.Tactic.Simp.BuiltinSimprocs.String
public import OSR.Toolkit.LogarithmicDerivative
import Mathlib.Data.String.Basic

@[expose] public section

/-!
# The logarithmic derivative of a product of powers, as an expression

`slopeE C` is the logarithmic derivative of `C`: a sum over the factors, in which a power `u ^ p`
counts `p u' / u`.  If it is zero, `C` is locally constant, and `C ∫ H` is an antiderivative of
`C H` (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The logarithmic derivative of a factor that is not a product or a power. -/
def logarithmicDerivativeOfAtomicFactor (e : Expr) : Option Expr :=
  if isConstantCoefficient "x" [] e then some (.int 0)
  else (symbolicDerivative "x" [] e).map fun d => productOmittingOne d (.pow e (.int (-1)))

/-- The logarithmic derivative of `e` with respect to `x`. -/
def symbolicLogarithmicDerivative : Expr → Option Expr
  | .app2 .mul a b => (symbolicLogarithmicDerivative a).bind fun a' => (symbolicLogarithmicDerivative b).map fun b' => sumOmittingZero a' b'
  | .app2 .root a b => if b = .int 2 then
      (symbolicLogarithmicDerivative a).map fun a' => productOmittingOne (.pow (.int 2) (.int (-1))) a'
      else logarithmicDerivativeOfAtomicFactor (.app2 .root a b)
  | .pow a e => if isConstantCoefficient "x" [] e then (symbolicLogarithmicDerivative a).map fun a' => productOmittingOne e a'
      else logarithmicDerivativeOfAtomicFactor (.pow a e)
  | e => logarithmicDerivativeOfAtomicFactor e

section
theorem assignmentWithIntegralValues_nil {𝕜 : Type} (ρ : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    assignmentWithIntegralValues ρ [] Φ "x" v = Function.update ρ "x" v := by simp [assignmentWithIntegralValues]

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

variable (I P) in
/-- What a factor that is not a product or a power needs to have a logarithmic derivative. -/
def AtomicFactorHasLogarithmicDerivative (ρ : String → 𝕜) (e : Expr) : Prop :=
  TermIsDefined I P ρ e ∧ exprValue I P ρ e ≠ 0 ∧
    if isConstantCoefficient "x" [] e then True else IsDifferentiableTerm I P "x" ρ e ∧ IsDifferentiableExponentialTerm I P "x" ρ e

variable (I P) in
/-- What `e` needs to have the logarithmic derivative `symbolicLogarithmicDerivative e`: every base has a value that is
not zero, and every power has a value. -/
def ExpressionHasLogarithmicDerivative (ρ : String → 𝕜) : Expr → Prop
  | .app2 .mul a b => ExpressionHasLogarithmicDerivative ρ a ∧ ExpressionHasLogarithmicDerivative ρ b
  | .app2 .root a b => if b = .int 2 then ExpressionHasLogarithmicDerivative ρ a ∧ I.rootDefined (exprValue I P ρ a) 2
      else AtomicFactorHasLogarithmicDerivative I P ρ (.app2 .root a b)
  | .pow a e => if isConstantCoefficient "x" [] e then ExpressionHasLogarithmicDerivative ρ a ∧ match e with
        | .int _ => True
        | _ => TermIsDefined I P ρ e ∧ P.powDefined (exprValue I P ρ a) (exprValue I P ρ e)
      else AtomicFactorHasLogarithmicDerivative I P ρ (.pow a e)
  | e => AtomicFactorHasLogarithmicDerivative I P ρ e

theorem hasLogarithmicDerivativeAsLeftFactorAt_logarithmicDerivativeOfAtomicFactor (L : InterpretationLaws I P) [CharZero 𝕜] {ρ : String → 𝕜} {e l : Expr}
    (h : logarithmicDerivativeOfAtomicFactor e = some l) (hk : AtomicFactorHasLogarithmicDerivative I P ρ e) :
    TermIsDefined I P ρ e ∧ HasLogarithmicDerivativeAsLeftFactorAt (fun v => exprValue I P (Function.update ρ "x" v) e) (exprValue I P ρ l)
      (ρ "x") := by
  obtain ⟨hd, h0, hk⟩ := hk
  have e0 : exprValue I P (Function.update ρ "x" (ρ "x")) e = exprValue I P ρ e := by
    rw [Function.update_eq_self]
  refine ⟨hd, ?_⟩
  unfold logarithmicDerivativeOfAtomicFactor at h
  split_ifs at h hk with hc
  · obtain rfl := Option.some_injective _ h
    refine ⟨by rwa [e0], ?_⟩
    have : (fun v => exprValue I P (Function.update ρ "x" v) e) = fun _ => exprValue I P ρ e := by
      funext v
      refine (L.exprValue_congr_assignment e fun n hn => ?_).1
      have := List.all_eq_true.1 hc n hn
      exact Function.update_of_ne (by simpa using this) _ _
    rw [this]
    simpa [exprValue] using hasDerivAt_const (ρ "x") (exprValue I P ρ e)
  · obtain ⟨d, hd', rfl⟩ := Option.map_eq_some_iff.1 h
    have := (L.hasDerivAt_symbolicDerivative (holes := []) ρ (fun _ => id) (ρ "x") rfl (fun _ _ _ => rfl) (by simp)
      e d hd' hd hk.1 hk.2).1
    simp only [assignmentWithIntegralValues_nil] at this
    have := HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt (by rwa [e0]) this
    rw [e0] at this
    simpa [exprValue_productOmittingOne, exprValue, zpow_neg_one] using this

/-- `symbolicLogarithmicDerivative` is the logarithmic derivative. -/
theorem hasLogarithmicDerivativeAsLeftFactorAt_symbolicLogarithmicDerivative (L : InterpretationLaws I P) [CharZero 𝕜] {ρ : String → 𝕜} :
    ∀ e l : Expr, symbolicLogarithmicDerivative e = some l → ExpressionHasLogarithmicDerivative I P ρ e → TermIsDefined I P ρ e ∧
      HasLogarithmicDerivativeAsLeftFactorAt (fun v => exprValue I P (Function.update ρ "x" v) e) (exprValue I P ρ l) (ρ "x") := by
  have at_x : ∀ e, exprValue I P (Function.update ρ "x" (ρ "x")) e = exprValue I P ρ e := fun e => by
    rw [Function.update_eq_self]
  have const : ∀ e, isConstantCoefficient "x" [] e = true → ∀ v,
      exprValue I P (Function.update ρ "x" v) e = exprValue I P ρ e := fun e hc v =>
    (L.exprValue_congr_assignment e fun n hn => Function.update_of_ne
      (by simpa using List.all_eq_true.1 hc n hn) _ _).1
  intro e
  induction e with
  | app2 o a b iha ihb =>
    intro l h hk
    by_cases ho : o = .mul
    · subst ho
      simp only [symbolicLogarithmicDerivative, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a', ha, b', hb, rfl⟩ := h
      obtain ⟨h1, h2⟩ := iha a' ha hk.1
      obtain ⟨h3, h4⟩ := ihb b' hb hk.2
      refine ⟨⟨h1, h3⟩, ?_⟩
      rw [exprValue_sumOmittingZero]
      exact h2.mul h4
    by_cases hr : o = .root ∧ b = .int 2
    · obtain ⟨rfl, rfl⟩ := hr
      simp only [symbolicLogarithmicDerivative, ite_true, Option.map_eq_some_iff] at h
      obtain ⟨a', ha, rfl⟩ := h
      simp only [ExpressionHasLogarithmicDerivative, ite_true] at hk
      obtain ⟨h1, h2⟩ := iha a' ha hk.1
      refine ⟨⟨h1, trivial, by simpa [exprValue] using hk.2⟩, ?_⟩
      have := h2.root L (by rw [at_x]; exact hk.2)
      simpa [exprValue_productOmittingOne, exprValue, zpow_neg_one] using this
    · have h' : logarithmicDerivativeOfAtomicFactor (.app2 o a b) = some l := by
        rw [← h]; cases o <;> simp_all [symbolicLogarithmicDerivative]
      have hk' : AtomicFactorHasLogarithmicDerivative I P ρ (.app2 o a b) := by
        cases o <;> simp_all [ExpressionHasLogarithmicDerivative]
      exact hasLogarithmicDerivativeAsLeftFactorAt_logarithmicDerivativeOfAtomicFactor L h' hk'
  | pow a e iha _ =>
    intro l h hk
    unfold symbolicLogarithmicDerivative at h
    unfold ExpressionHasLogarithmicDerivative at hk
    split_ifs at h hk with hc
    · obtain ⟨a', ha, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h1, h2⟩ := iha a' ha hk.1
      have h0 : exprValue I P ρ a ≠ 0 := by have := h2.ne_zero; rwa [at_x] at this
      rw [exprValue_productOmittingOne]
      by_cases hz : ∃ z, e = .int z
      · obtain ⟨z, rfl⟩ := hz
        refine ⟨⟨h1, fun _ => h0⟩, ?_⟩
        have := h2.pow (p := (z : 𝕜)) L.pow (by rw [at_x]; exact L.pow.int_defined _ z h0)
          (by rw [at_x, L.pow.pow_int]; exact zpow_ne_zero z h0)
        simp only [L.pow.pow_int] at this
        exact this
      · have hv : ∀ ρ' : String → 𝕜, exprValue I P ρ' (.pow a e) = P.pow (exprValue I P ρ' a) (exprValue I P ρ' e) := by
          intro ρ'; cases e <;> first | rfl | exact absurd ⟨_, rfl⟩ hz
        have hk2 : TermIsDefined I P ρ e ∧ P.powDefined (exprValue I P ρ a) (exprValue I P ρ e) := by
          revert hk; cases e <;> first | exact fun h => h.2 | exact absurd ⟨_, rfl⟩ hz
        refine ⟨?_, ?_⟩
        · cases e <;> first | exact ⟨h1, hk2.1, Or.inr hk2.2⟩ | exact absurd ⟨_, rfl⟩ hz
        · simp only [hv, const e hc]
          exact h2.pow L.pow (by rw [at_x]; exact hk2.2)
            (by rw [at_x]; exact L.alg.ne_zero _ _ hk2.2)
    · exact hasLogarithmicDerivativeAsLeftFactorAt_logarithmicDerivativeOfAtomicFactor L h hk
  | _ => intro l h hk; exact hasLogarithmicDerivativeAsLeftFactorAt_logarithmicDerivativeOfAtomicFactor L h hk

end

/-- **A locally constant factor.**  Where the integrand is defined, `H` and the powers in `C` are
defined, the logarithmic derivative `l` of `C` is zero, and `C H` is the integrand. -/
theorem InterpretationLaws.rewriting_holds_of_logarithmic_derivative {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F C H : Expr} {n : String} (l : Expr) (hl : symbolicLogarithmicDerivative C = some l)
    (hn : (decide (n ≠ "x") && containsNoIntegral [n] C) = true)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) →
        TermIsDefined I P (Function.update env "x" x) H ∧ ExpressionHasLogarithmicDerivative I P (Function.update env "x" x) C ∧
          exprValue I P (Function.update env "x" x) l = 0 ∧
          exprValue I P (Function.update env "x" x) C * exprValue I P (Function.update env "x" x) H =
            exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .mul C (.var n)) [(n, H)] := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  refine L.reduction_holds_of_factor_derivative_zero hn fun env hc x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h env hc x hx
  obtain ⟨h5, h6⟩ := hasLogarithmicDerivativeAsLeftFactorAt_symbolicLogarithmicDerivative L C l hl h2
  refine ⟨⟨h1, trivial⟩, h5, ?_, h4⟩
  have := h6.deriv
  rw [h3, zero_mul] at this
  simpa only [Function.update_idem, Function.update_self] using this

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A power with the exponent `p - j` for an integer `j`. -/
theorem InterpretationLaws.pow_sub_int (L : InterpretationLaws I P) {u p : 𝕜} (h : u ≠ 0) (j : ℤ) :
    P.pow u (p + -1 * j) = P.pow u p * (u ^ j)⁻¹ := by
  rw [show p + -1 * (j : 𝕜) = p + ((-j : ℤ) : 𝕜) by push_cast; ring, L.pow.pow_add_int _ _ _ h,
    zpow_neg]

/-- A power with the exponent `2 (p - j)` for an integer `j`. -/
theorem InterpretationLaws.pow_two_sub_int (L : InterpretationLaws I P) {u p : 𝕜} (h : u ≠ 0) (j : ℤ) :
    P.pow u (2 * (p + -1 * j)) = P.pow u (2 * p) * ((u ^ j) ^ 2)⁻¹ := by
  rw [show 2 * (p + -1 * (j : 𝕜)) = 2 * p + ((-(j * 2) : ℤ) : 𝕜) by push_cast; ring,
    L.pow.pow_add_int _ _ _ h, zpow_neg, zpow_mul]
  norm_cast

theorem InterpretationLaws.defined_sub_int (L : InterpretationLaws I P) {u p : 𝕜} (j : ℤ) :
    P.powDefined u (p + -1 * j) ↔ P.powDefined u p := by
  have := L.powDefined_add_neg_int_iff (u := u) (p := p) j
  rwa [neg_eq_neg_one_mul] at this

theorem InterpretationLaws.defined_two_sub_int (L : InterpretationLaws I P) {u p : 𝕜} (j : ℤ) :
    P.powDefined u (2 * (p + -1 * j)) ↔ P.powDefined u (2 * p) := by
  rw [show 2 * (p + -1 * (j : 𝕜)) = 2 * p + -1 * ((2 * j : ℤ) : 𝕜) by push_cast; ring]
  exact L.defined_sub_int _

end

/-- The values in the obligations of `InterpretationLaws.rewriting_holds_of_logarithmic_derivative`, for the rule `r`. -/
macro "slope_values" "[" r:ident "]" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (config := {decide := true}) only [$r:ident, AllConditionsHold, ConditionHolds, ExpressionHasLogarithmicDerivative, AtomicFactorHasLogarithmicDerivative, isConstantCoefficient,
    Expr.varList, List.all_cons, List.all_nil, List.all_append, IsDifferentiableTerm, IsDifferentiableExponentialTerm, exponentsAreFreeOfVariable,
    List.cons_append, List.nil_append, bne_self_eq_false, List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_and, ite_true, ite_false, TermIsDefined, exprValue, Expr.closed,
    Expr.args, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, exprValue_sumOmittingZero, exprValue_productOmittingOne, exprValue_powerOmittingTrivialExponent,
    Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq, String.reduceBNe,
    not_false_eq_true, Bool.false_eq_true, Bool.true_and, false_and, false_or, true_and, and_true,
    Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, zpow_neg_one, zpow_ofNat,
    Int.reduceLT, Int.reduceSub, zpow_one, zero_add, mul_zero, mul_one, IsEmpty.forall_iff,
    implies_true, forall_const, OfNat.ofNat_ne_zero, one_ne_zero] $(l)?)

end OSR.Toolkit
