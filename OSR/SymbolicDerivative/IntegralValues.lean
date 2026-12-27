module

public import OSR.Calculus
import OSR.Rewrite

@[expose] public section

/-! # Values of expressions without the integrals that an assignment adds. -/

namespace OSR.SymbolicDerivative
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable {I : FieldInterpretation 𝕜}

/-! ## Explicit terms plus a residual integral -/

/-- `E` evaluated with the holes of a recursive rule read as antiderivatives, when `E` mentions
no hole. -/
theorem eval_assignmentWithIntegralValues_of_not_mem_single_integral {E : Expr} (hE : "I1" ∉ E.varList) (env : String → 𝕜)
    (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    eval I (assignmentWithIntegralValues env ["I1"] Φ "x" v) E = eval I (Function.update env "x" v) E ∧
      (Defined I (assignmentWithIntegralValues env ["I1"] Φ "x" v) E ↔ Defined I (Function.update env "x" v) E) := by
  have h : ∀ n ∈ E.varList, assignmentWithIntegralValues env ["I1"] Φ "x" v n = Function.update env "x" v n := by
    intro n hn
    have hI : n ≠ "I1" := fun h => hE (h ▸ hn)
    simp [assignmentWithIntegralValues, Function.update, hI]
  exact ⟨Calculus.eval_congr I E h, Calculus.defined_congr I E h⟩

/-! ## Several residual integrals -/

/-- An expression free of `x` and of the holes reads the same under `assignmentWithIntegralValues` as under `env`. -/
theorem eval_assignmentWithIntegralValues_const {K : Expr} {holes : List String} (hKx : "x" ∉ K.varList)
    (hK : ∀ h ∈ holes, h ∉ K.varList) (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    eval I (assignmentWithIntegralValues env holes Φ "x" v) K = eval I env K ∧
      (Defined I (assignmentWithIntegralValues env holes Φ "x" v) K ↔ Defined I env K) := by
  have h' : ∀ n ∈ K.varList, assignmentWithIntegralValues env holes Φ "x" v n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun h => hKx (h ▸ hn)
    have hh : n ∉ holes := fun h => hK n h hn
    simp [assignmentWithIntegralValues, Function.update, hx, hh]
  exact ⟨Calculus.eval_congr I K h', Calculus.defined_congr I K h'⟩

/-- An expression free of the holes reads the same under `assignmentWithIntegralValues` as under `update env x v`. -/
theorem eval_assignmentWithIntegralValues_of_not_mem {E : Expr} {holes : List String} (hE : ∀ h ∈ holes, h ∉ E.varList)
    (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    eval I (assignmentWithIntegralValues env holes Φ "x" v) E = eval I (Function.update env "x" v) E ∧
      (Defined I (assignmentWithIntegralValues env holes Φ "x" v) E ↔ Defined I (Function.update env "x" v) E) := by
  have h' : ∀ n ∈ E.varList, assignmentWithIntegralValues env holes Φ "x" v n = Function.update env "x" v n := by
    intro n hn
    have hh : n ∉ holes := fun h => hE n h hn
    by_cases hx : n = "x"
    · subst hx; simp [assignmentWithIntegralValues]
    · simp [assignmentWithIntegralValues, Function.update, hx, hh]
  exact ⟨Calculus.eval_congr I E h', Calculus.defined_congr I E h'⟩

end OSR.SymbolicDerivative
