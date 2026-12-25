module

public import OSR.HeadSemantics

@[expose] public section

/-!
# Rules that expand one factor of the integrand

RUBI's `∫ (c x)^m (a + b x^2)^p dx = ∫ ExpandIntegrand[…] dx` with a natural number `p` writes one
factor of the integrand as a sum.  Here the new integrand is `c₁ (c₂ (… s))` with the other factors
`c₁, c₂, …` unchanged and the sum `s` in place of the factor.

* `Expr.factors`: the factors of a product, in order;
* `Expr.cofactors`, `Expr.expandedFactor`: the parts `[c₁, c₂, …]` and `s` of the new integrand;
* `reductionHoldsForAllExponents_of_same_value`: the integrand may be replaced by an expression with the same
  value wherever the integrand is defined;
* `reductionHoldsForAllExponents_expand_factor`: the rule holds if `s` has the value of the factor wherever the
  factor is defined.
-/

namespace OSR

/-- The factors of a product, in order. -/
def Expr.factors : Expr → List Expr
  | .app2 .mul a b => a.arccosh_factors_defined_and_hasDerivAt ++ b.arccosh_factors_defined_and_hasDerivAt
  | e => [e]

/-- `[c₁, c₂, …]` for `c₁ (c₂ (… s))`. -/
def Expr.cofactors : Expr → List Expr
  | .app2 .mul c s => c :: s.cofactors
  | _ => []

/-- `s` for `c₁ (c₂ (… s))`. -/
def Expr.expandedFactor : Expr → Expr
  | .app2 .mul _ s => s.expandedFactor
  | e => e

end OSR

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section Values

variable {α : Type} [Field α] (I : FieldInterpretation α) (P : PowerExtension I) (ρ : String → α)

/-- A product is defined where its factors are, and its value is the product of their values. -/
theorem factors_read (e : Expr) :
    (DefinedWithPowers I P ρ e ↔ ∀ f ∈ e.factors, DefinedWithPowers I P ρ f) ∧
      evalWithPowers I P ρ e = (e.factors.map (evalWithPowers I P ρ)).prod := by
  induction e with
  | app2 o a b iha ihb =>
    cases o with
    | mul =>
      constructor
      · change DefinedWithPowers I P ρ a ∧ DefinedWithPowers I P ρ b ↔ ∀ f ∈ a.arccosh_factors_defined_and_hasDerivAt ++ b.arccosh_factors_defined_and_hasDerivAt, DefinedWithPowers I P ρ f
        rw [List.forall_mem_append, ← iha.1, ← ihb.1]
      · change evalWithPowers I P ρ a * evalWithPowers I P ρ b = ((a.arccosh_factors_defined_and_hasDerivAt ++ b.arccosh_factors_defined_and_hasDerivAt).map (evalWithPowers I P ρ)).prod
        rw [List.map_append, List.prod_append, ← iha.2, ← ihb.2]
    | _ => simp [Expr.factors]
  | _ => simp [Expr.factors]

/-- `factors_read` for several expressions together. -/
theorem flat_map_factors_read (cs : List Expr) :
    ((∀ f ∈ cs.flatMap Expr.factors, DefinedWithPowers I P ρ f) ↔ ∀ c ∈ cs, DefinedWithPowers I P ρ c) ∧
      ((cs.flatMap Expr.factors).map (evalWithPowers I P ρ)).prod = (cs.map (evalWithPowers I P ρ)).prod := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    constructor
    · rw [List.flatMap_cons, List.forall_mem_append, List.forall_mem_cons, ih.1,
        ← (factors_read I P ρ c).1]
    · rw [List.flatMap_cons, List.map_append, List.prod_append, ih.2, List.map_cons, List.prod_cons,
        ← (factors_read I P ρ c).2]

/-- `c₁ (c₂ (… s))` is defined where its parts are, and its value is the product of their values. -/
theorem expanded_factor_read (H : Expr) :
    (DefinedWithPowers I P ρ H ↔ (∀ c ∈ H.cofactors, DefinedWithPowers I P ρ c) ∧ DefinedWithPowers I P ρ H.expandedFactor) ∧
      evalWithPowers I P ρ H = (H.cofactors.map (evalWithPowers I P ρ)).prod * evalWithPowers I P ρ H.expandedFactor := by
  induction H with
  | app2 o a b iha ihb =>
    cases o with
    | mul =>
      constructor
      · change DefinedWithPowers I P ρ a ∧ DefinedWithPowers I P ρ b ↔
          (∀ c ∈ a :: b.cofactors, DefinedWithPowers I P ρ c) ∧ DefinedWithPowers I P ρ b.expandedFactor
        rw [List.forall_mem_cons, and_assoc, ← ihb.1]
      · change evalWithPowers I P ρ a * evalWithPowers I P ρ b =
          ((a :: b.cofactors).map (evalWithPowers I P ρ)).prod * evalWithPowers I P ρ b.expandedFactor
        rw [List.map_cons, List.prod_cons, mul_assoc, ← ihb.2]
    | _ => simp [Expr.cofactors, Expr.expandedFactor]
  | _ => simp [Expr.cofactors, Expr.expandedFactor]

end Values

/-- The new integrand of a rule with one integral. -/
def newIntegrand (r : CalculusRule) : Expr :=
  match r.integrals with
  | [i] => i.2
  | _ => .int 0

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x : String}

/-- `∫ F dx = ∫ H dx` if `H` has the value of `F` wherever `F` is defined. -/
theorem reductionHoldsForAllExponents_of_same_value {n : String} (hn : n ≠ x) {cs : List Condition} {F H : Expr}
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
      DefinedWithPowers I P (Function.update env x t) F →
        DefinedWithPowers I P (Function.update env x t) H ∧
          evalWithPowers I P (Function.update env x t) H = evalWithPowers I P (Function.update env x t) F) :
    ReductionHoldsForAllExponents I P x cs F (.var n) [(n, H)] := by
  intro env hc t hd
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 hi
    exact hd.mono fun v hv => (h env hc v hv).1
  · have h₁ := hΦ _ List.mem_cons_self
    rw [← (h env hc t hd.self_of_nhds).2]
    refine h₁.congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp [evalWithPowers, assignmentWithIntegralValues, Function.update_of_ne hn]

/-- **`∫ F dx = ∫ c₁ (c₂ (… s)) dx`** if the factors of `F` are those of `c₁, c₂, …` and of `e`, and
`s` has the value of `e` wherever `e` is defined. -/
theorem reductionHoldsForAllExponents_expand_factor {n : String} (hn : n ≠ x) {cs : List Condition} {F H e : Expr}
    (hF : F.factors.Perm (H.cofactors.flatMap Expr.factors ++ e.factors))
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
      DefinedWithPowers I P (Function.update env x t) e →
        DefinedWithPowers I P (Function.update env x t) H.expandedFactor ∧
          evalWithPowers I P (Function.update env x t) H.expandedFactor =
            evalWithPowers I P (Function.update env x t) e) :
    ReductionHoldsForAllExponents I P x cs F (.var n) [(n, H)] := by
  refine reductionHoldsForAllExponents_of_same_value hn fun env hc v hv => ?_
  have h₁ : ∀ f ∈ H.cofactors.flatMap Expr.factors ++ e.factors,
      DefinedWithPowers I P (Function.update env x v) f := fun f hf =>
    (factors_read I P _ F).1.1 hv f (hF.mem_iff.2 hf)
  rw [List.forall_mem_append, (flat_map_factors_read I P _ _).1, ← (factors_read I P _ e).1] at h₁
  obtain ⟨h₂, h₃⟩ := h env hc v h₁.2
  refine ⟨(expanded_factor_read I P _ H).1.2 ⟨h₁.1, h₂⟩, ?_⟩
  rw [(expanded_factor_read I P _ H).2, h₃, (factors_read I P _ F).2, (hF.map _).prod_eq,
    List.map_append, List.prod_append, (flat_map_factors_read I P _ _).2,
    ← (factors_read I P _ e).2]

end OSR.Toolkit
