module

public import OSR.Core.Calculus
public import OSR.Rule
import OSR.FractionalPower.Semantics
import OSR.IntegrationFindings

@[expose] public section
noncomputable section

/-! # Conditions and sample values for rules about binomials. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

def sampleWithBZeroAndMThree (s:String) : K := if s="b" then 0 else if s="m" then 3 else 1

end

section
open OSR OSR.Calculus

abbrev bTimesCMinusATimesDNonzeroCondition := Condition.ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
  (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

def sampleWithBOneAndGivenAP (a p : ℝ) (s : String) : ℝ :=
  if s="p" then p else if s="a" then a else if s="b" then 1 else 0

def RealRuleAppliesAtOneWithNonzeroIntegrand (r : CalculusRule) := ∃ env : String → ℝ, (∀ g∈r.conditions,g.Holds .real env) ∧
  (∀ᶠ v in 𝓝 (1:ℝ), Defined FieldInterpretation.real (Function.update env "x" v) r.body) ∧
  eval FieldInterpretation.real (Function.update env "x" 1) r.body ≠ 0

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def sampleWithBMPZero {K : Type} [Zero K] [One K] (s : String) : K := if s = "b" ∨ s = "m" ∨ s = "p" then 0 else 1

end

section
open OSR OSR.Calculus Filter Topology

abbrev bTimesCTimesN := Expr.app2 .mul (Expr.app2 .mul (.var "b") (.var "c")) (.var "n")

abbrev bNonzeroOrMOneCondition := Condition.or (.ne (.var "b") (.int 0)) (.eq (.var "m") (.int 1))

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem complex_ne_of_pos_and_ne_of_lt_neg_one (p : ℂ) :
    (FieldInterpretation.complex.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (FieldInterpretation.complex.lt p (-1) → p + 1 ≠ 0) := by
  simp only [FieldInterpretation.complex]
  refine ⟨fun h => ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩, fun h h0 => ?_⟩ <;>
    have h1 := congrArg Complex.re h0 <;> have h2 := h.2.2 <;> simp at h1 h2 <;> linarith

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem pow_two_defined_or (x : 𝕜) (q : Prop) :
    (∃ n, OSR.intValue? (2 : 𝕜) = some n ∧ (n < 0 → ¬x = 0)) ∨ q :=
  Or.inl ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), fun h => absurd h (by norm_num)⟩

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

def sampleWithBDFZero (s:String) : K := if s="b" ∨ s="d" ∨ s="f" then 0 else 1

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The value `1` at the listed metavariables and `0` at the others. -/
def sampleOnesOnNames (names : List String) : String → 𝕜 := fun s => if s ∈ names then 1 else 0

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem string_m_ne_x : ("m" : String) ≠ "x" := by decide

end

end OSR.Toolkit
