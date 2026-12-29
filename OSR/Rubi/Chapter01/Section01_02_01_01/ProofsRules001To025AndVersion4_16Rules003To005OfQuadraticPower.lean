module

public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01.Lemmas
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
public import OSR.Toolkit.QuadraticRuleCopies
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.WeightedRecurrence
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsAtRepeatedQuadraticRoots -- shake: keep (export discovers the refutations here)
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.QuadraticPowers
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.SampleValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate : CalculusRule := {rubi01_02_01_01Rule001QuadraticPowerRewriting with
  id := rubi01_02_01_01Rule001QuadraticPowerRewriting.id ++ "Nondegenerate", conditions := [.eq (.app2 .add (.pow (.var "b") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int (4))) (.var "a")) (.var "c"))) (.int (0)), .int (.var "p")] ++ [.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0))]}

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate.body rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate.integrals[0].2 _root_.OSR.Toolkit.reciprocalOfCPowerP := by
  intro env gs z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some (2:ℤ) := (I.toInt?_eq _ _).2 (by norm_num)
  have rel := gs rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate,rubi01_02_01_01Rule001QuadraticPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at rel
  have guard := gs rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate.conditions[2] (by exact List.getElem_mem ..)
  project [rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate,rubi01_02_01_01Rule001QuadraticPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,Condition.Holds] at guard
  rcases hp : I.toInt? (env "p") with _|jp
  · project [rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate,rubi01_02_01_01Rule001QuadraticPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp] at source
  have vp := (I.toInt?_eq _ _).1 hp
  have dblp : I.toInt? (2*env "p")=some (2*jp) := (I.toInt?_eq _ _).2 (by rw [vp];push_cast;ring)
  project [rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate,rubi01_02_01_01Rule001QuadraticPowerRewriting,assignmentWithUAndX,_root_.OSR.Toolkit.reciprocalOfCPowerP,Defined,eval,im,i2,hp,dblp] at source ⊢
  have branch : env "c"≠0 ∨ jp=0 := by
    rcases guard with hc|hz
    · exact Or.inl hc
    · right
      exact_mod_cast (show (jp:K)=0 by rw [←vp,hz])
  obtain ⟨neg,nz,shift,val⟩ := quadratic_zpow_eq_square_of_discriminant_zero (env "a") (env "b") (env "c") (z) jp (by linear_combination rel) branch (by grind)
  grind

theorem rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate_holds_real_integer_exponents : rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate_weightedRecurrenceStep _)

theorem rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents : rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate.Holds .complex := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.reciprocalOfCPowerP) (by decide) (rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate_weightedRecurrenceStep _)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction with NeQ[Multiply[2, c, Add[Multiply[2, p], 1]], 0] (numerically checked) -/
def rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:5"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "p")) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .int (.app2 .mul (.int 4) (.var "p")),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0)]
  priority := 9021
  description := "rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction with NeQ[Multiply[2, c, Add[Multiply[2, p], 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:5" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#5"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.1 #3 when 2 c (2 p + 1) ≠ 0 -/
def rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:3"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "p"]
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0)]
  priority := 7140
  description := "RUBI 1.2.1.1 #3 when 2 c (2 p + 1) ≠ 0"
  provenance := Section01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:3" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#3"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.1 #3** with `2 c (2 p + 1) ≠ 0`. -/
theorem rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate.body
      rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hK : 2 * env "c" * (2 * env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "b" ^ 2 + -1 * 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, Toolkit.toInt_two] using h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate.body ↔
      (q < 0 → env "a" + env "b" * w + env "c" * w ^ 2 ≠ 0) := by
    intro w
    simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate, Defined, eval, hkp, Toolkit.toInt_two]
  have hDG : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate.result ↔
      (q < 0 → env "a" + env "b" * w + env "c" * w ^ 2 ≠ 0) := by
    intro w
    simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate, Defined, eval, hkp, Toolkit.toInt_neg_one, Toolkit.toInt_two, hK]
  have hE : ∀ w, eval I (Function.update env "x" w) rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate.result =
      (env "b" + 2 * env "c" * w) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ q *
        (2 * env "c" * (2 * env "p" + 1))⁻¹ := by
    intro w
    simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate, eval, hkp, Toolkit.toInt_neg_one, Toolkit.toInt_two]
  have hEF : eval I (Function.update env "x" t) rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate.body =
      (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
    simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate, eval, hkp, Toolkit.toInt_two]
  have ht := (hD t).1 hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact (hDG w).2 ((hD w).1 hw)
  · have hne : env "a" + env "b" * t + env "c" * t ^ 2 ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have key : (q : 𝕜) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1) *
        (env "a" + env "b" * t + env "c" * t ^ 2) =
          (q : 𝕜) * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      rcases em (q = 0) with h0 | h0
      · subst h0
        simp
      · have hx1 : env "a" + env "b" * t + env "c" * t ^ 2 ≠ 0 ∨ 0 ≤ q - 1 := by
          by_cases h : q < 0
          · exact Or.inl (ht h)
          · exact Or.inr (by omega)
        rw [show (env "a" + env "b" * t + env "c" * t ^ 2) ^ q =
            (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1) *
              (env "a" + env "b" * t + env "c" * t ^ 2) by
          rw [← Toolkit.zpow_add_one_of _ _ hx1, sub_add_cancel]]
        ring
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate.result) =
        fun w => (env "b" + 2 * env "c" * w) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ q *
          (2 * env "c" * (2 * env "p" + 1))⁻¹ from funext hE]
    have hQ : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine (((((hasDerivAt_id' t).const_mul (2 * env "c")).const_add (env "b")).mul
      (HasDerivAt.comp t (hasDerivAt_zpow q _ hne) hQ)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1) = R at key ⊢
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = V at key ⊢
    rw [hp] at hK ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hK]
    linear_combination (4 * env "c") * key + ((q : 𝕜) * R) * heq

theorem rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate.Holds .real :=
  rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.1 #5** with `2 c (2 p + 1) ≠ 0` and `p > 0`: `(b + 2 c x)² - (b² - 4 a c) = 4 c (a + b x + c x²)`. -/
theorem rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate.conditions rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate.body rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate.result rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW : (2 * env "c" * (2 * env "p" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgp := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate])
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate, Defined, eval, hkp] at h
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hq1 : 0 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((0 : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have e3 : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e4 : I.toInt? (env "p" - 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have e5 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, e3, e4, e5, Toolkit.toInt_two]
      first | done | (intro h; omega) | omega
  · exact Eventually.of_forall fun w => by
      simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkp, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      first | done | exact ⟨⟨fun h' => absurd h' (by omega), hW'⟩, hW'⟩ | exact ⟨fun h' => absurd h' (by omega), hW'⟩ | tauto
  · simp only [rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1)) t := by
      convert hΦ using 1
      simp [eval, e3, e4, e5, Toolkit.toInt_two]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate.body = (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate, eval, hkp, Toolkit.toInt_two]
    set u := (2 * env "c" * (2 * env "p" + 1))⁻¹ with hu_def
    have hU : (2 * env "c" * (2 * env "p" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate.result) =
        fun w => (env "b" + 2 * env "c" * w) * u * (env "a" + env "b" * w + env "c" * w ^ 2) ^ q + -1 * env "p" * (env "b" ^ 2 + -1 * 4 * env "a" * env "c") * u * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hkp, Toolkit.toInt_two, Toolkit.toInt_neg_one, hu_def]
      try ring
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w + env "c" * w ^ 2)) (env "b" + env "c" * (2 * t)) t := by
      have := (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add ((hasDerivAt_pow 2 t).const_mul (env "c"))
      convert this using 1 <;> first | (norm_num; done) | (norm_num; ring) | ring | (funext w; simp only [id]; ring) | (funext w; simp only [id])
    have hN : HasDerivAt (fun w => env "b" + 2 * env "c" * w) (2 * env "c") t := by
      have := ((hasDerivAt_id' t).const_mul (2 * env "c")).const_add (env "b")
      convert this using 1 <;> first | (norm_num; done) | (norm_num; ring) | ring | (funext w; simp only [id]; ring) | (funext w; simp only [id])
    refine (((hN.mul_const u).mul (HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hin)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def]
    have hYA : (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1) * (env "a" + env "b" * t + env "c" * t ^ 2) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hYA]
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ (q - 1) = Y
    clear_value u
    simp only [hp] at hU ⊢
    push_cast
    linear_combination (Y * (env "a" + env "b" * t + env "c" * t ^ 2)) * hU

theorem rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate.Holds .real :=
  rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate.Holds .complex :=
  rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.2.1.1 #20 fails over `ℝ` at `b = 2`, with `1` for every other parameter: the integrand is
defined near `x = 1`, and the new integrand is not defined at `x = 1`. -/
theorem rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution_not_holds_real : ¬rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution.HoldsForAllExponents .real := by
  intro h
  have hΦ := Toolkit.substitution_integral_defined rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution h
    (fun s => if s = "b" then 2 else 1)
    (by real_defined [rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational, Toolkit.real_pow_four
        v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rubi01_02_01_01Rule020OneOverSqrtQuadraticSubstitution, substitutedValueAtWithPowers, List.lookup, Toolkit.real_root_one_and_four, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.1 #13: rewriting as the same integral. -/
theorem rubi01_02_01_01Rule013QuadraticPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule013QuadraticPowerUnevaluated.conditions
      rubi01_02_01_01Rule013QuadraticPowerUnevaluated.body rubi01_02_01_01Rule013QuadraticPowerUnevaluated.result
      rubi01_02_01_01Rule013QuadraticPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_01Rule013QuadraticPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_01Rule013QuadraticPowerUnevaluated_holds_real : rubi01_02_01_01Rule013QuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_01Rule013QuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_01Rule013QuadraticPowerUnevaluated_holds_complex : rubi01_02_01_01Rule013QuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_01Rule013QuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.1.1 #6: closed form. -/
theorem rubi01_02_01_01Rule016OneOverQuadraticToThreeHalvesClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_01Rule016OneOverQuadraticToThreeHalvesClosedForm.conditions
      rubi01_02_01_01Rule016OneOverQuadraticToThreeHalvesClosedForm.body rubi01_02_01_01Rule016OneOverQuadraticToThreeHalvesClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_02_01_01Rule016OneOverQuadraticToThreeHalvesClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn1 := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬b ^ 2 + -(4 * a * c) = 0 ∧ ¬I.root (a + b * x + c * x ^ 2) 2 = 0 ∨
    P.powDefined ((b ^ 2 + (-(4 * a * c))) * I.root (a + b * x + c * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbc1 : I.root (a + b * x + c * x ^ 2) 2 ≠ 0 := fun h => hbc0 (by rw [h]; simp)
    exact Or.inl (by grind)
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (ic.root _ hba.self_of_nhds hbb0)
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _))).const_mul _).fun_inv
    (by grind))).fun_neg).congr_deriv ?_
  clear hba hbb hbc
  generalize I.root (a + b * t + c * t ^ 2) 2 = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  have hbc_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_01_01Rule016OneOverQuadraticToThreeHalvesClosedForm_holds_real : rubi01_02_01_01Rule016OneOverQuadraticToThreeHalvesClosedForm.HoldsForAllExponents .real :=
  rubi01_02_01_01Rule016OneOverQuadraticToThreeHalvesClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_02_01_01Rule016OneOverQuadraticToThreeHalvesClosedForm_holds_complex : rubi01_02_01_01Rule016OneOverQuadraticToThreeHalvesClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_01Rule016OneOverQuadraticToThreeHalvesClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section
open OSR OSR.Calculus

/-- `r1211c17` with the condition `b^2 - 4 a c ≠ 0`. -/
def rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_01_01Rule017QuadraticPowerReductionCopy with
    id := "integration.rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate"
    conditions := rubi01_02_01_01Rule017QuadraticPowerReductionCopy.conditions ++ [.ne (.app2 .add (.pow (.var "b")
      (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c"))))
      (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.1 #17: raising `p` by 1. -/
theorem rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate.conditions
      rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate.body
        rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate.result
      rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate, rubi01_02_01_01Rule017QuadraticPowerReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hl1, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize hz1 : a + b * t + c * t ^ 2 = z1 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate_holds_real : rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate_holds_complex : rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_02_01_01Rule017QuadraticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_02_01_01Rule014QuadraticPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate : CalculusRule := {rubi01_02_01_01Rule014QuadraticPowerReduction with
  id := rubi01_02_01_01Rule014QuadraticPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_01_01Rule014QuadraticPowerReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "a"))
      (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)]}

theorem rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate.conditions rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate.body
        rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate.result rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate, rubi01_02_01_01Rule014QuadraticPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, H2, H3⟩ := hc
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜)) (r := (a + b * x + c
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ hF)
      (by ring) (rfl)
  have hz1 : (a + b * x + c * x ^ 2) ^ (k1 + 1) = (a + b * x + c * x ^ 2) ^ k1 * (a + b * x + c
      * x ^ 2) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ hF) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜) + 1) (r := (a + b * x + c
      * x ^ 2) ^ k1 * (a + b * x + c * x ^ 2)) (k1 + 1) ((L.pow.ne_zero _ _ hF))
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * x + c * x ^ 2) (e := (k1 : 𝕜) + 1 + -1) (r := (a + b
      * x + c * x ^ 2) ^ k1) k1 ((L.pow.ne_zero _ _ hF))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H3 (by linear_combination h)
  have hn3 : ((k1 : 𝕜) + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show ((k1 : 𝕜) + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * ((k1 : 𝕜) + 1) * (4 * a
        * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨hp2.1, ⟨⟨hp2.1, hn3⟩, hn3⟩, ?_⟩
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize (a + b * x + c * x ^ 2) ^ k1 = X1 at *
  generalize eD1 : (k1 : 𝕜) + 1 = D1 at *
  generalize eD2 : b ^ 2 + -1 * 4 * a * c = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate_holds_real : rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate_holds_complex : rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_02_01_01Rule014QuadraticPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_02_01_01Rule015QuadraticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule015QuadraticPowerReduction.conditions rubi01_02_01_01Rule015QuadraticPowerReduction.body rubi01_02_01_01Rule015QuadraticPowerReduction.result rubi01_02_01_01Rule015QuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_01Rule015QuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_01Rule015QuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨Hg1, -, H1, H2⟩ := hc
  have hp1 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1 * 1) (r := P.pow (a + b * x + c
      * x ^ 2) p * (a + b * x + c * x ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 2 * p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : 2 * c * (2 * p + 1) ≠ 0 := by
    rw [show 2 * c * (2 * p + 1) = 2 * c * (2 * p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x + c * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ hF)
  have hn3 : 2 * p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize eD1 : a + b * x + c * x ^ 2 = D1 at *
  generalize eD2 : 2 * p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_01_01Rule015QuadraticPowerReduction_holds_real : rubi01_02_01_01Rule015QuadraticPowerReduction.HoldsForAllExponents .real := rubi01_02_01_01Rule015QuadraticPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_01_01Rule015QuadraticPowerReduction_holds_complex : rubi01_02_01_01Rule015QuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_01Rule015QuadraticPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_01Rule001QuadraticPowerRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_01Rule001QuadraticPowerRewriting, rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_01Rule001QuadraticPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_01Rule001QuadraticPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_01Rule001QuadraticPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_01Rule001QuadraticPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_01Rule001QuadraticPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate) rfl [(.or (.ne (.var "c") (.int 0)) (.eq (.var "p") (.int 0)))]
    (by simp [rubi01_02_01_01Rule001QuadraticPowerRewriting, rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_01Rule001QuadraticPowerRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_01_01Rule001QuadraticPowerRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_01Rule001QuadraticPowerRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_01Rule001QuadraticPowerRewriting])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_01Rule001QuadraticPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm_holds_complex_integer_exponents : rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm, rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm])
      have h1 := h (.ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm_holds_real_integer_exponents : rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm, rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm])
      have h1 := h (.ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))) (by simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_01Version4_16Rule003QuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction_holds_complex_integer_exponents : rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction, rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction])
      have h2 := h (.int (.app2 .mul (.int 4) (.var "p"))) (by simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction_holds_real_integer_exponents : rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction, rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction])
      have h2 := h (.int (.app2 .mul (.int 4) (.var "p"))) (by simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_01Version4_16Rule005QuadraticPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_01Version4_16Rule005QuadraticPowerReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 1.2.1.1 #7, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.var "c") (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x"))) (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]
  independent := ["a", "b", "c"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 201474
  description := "Rubi 4.17.3.0 1.2.1.1 #7"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m#7"

theorem rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate.conditions rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate.body rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate.result rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, Hg1⟩ := hc
  have hn1 : 4 * c * (a + b * x + c * x ^ 2) ≠ 0 := by
    rw [show 4 * c * (a + b * x + c * x ^ 2) = 4 * c * (a + b * x + c * x ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hF)
  have hn2 : b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn3 : b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn4 : (b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x) * (b
      * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x) ≠ 0 := by
    rw [show (b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x) * (b
        * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x) = (1 / 4) * (b + 2 * c
        * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) * (b + 2 * c * x + I.root (b ^ 2 + -1 * 4 * a
        * c) 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)
  refine ⟨⟨⟨(L.rootDefined_of_nonneg _ Hg1), (L.rootDefined_of_nonneg _ Hg1)⟩, hn4⟩, ?_⟩
  have hn5 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2
        * c * x - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn6 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c
        * x + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X1 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X1 * 2⁻¹ + c * x = D1 at *
  generalize eD2 : b * 2⁻¹ + X1 * 2⁻¹ + c * x = D2 at *
  generalize eD3 : (-b ^ 2 + X1 ^ 2) / ((-1) * 4 * c) + b * x + c * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate_holds_real : rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate.HoldsForAllExponents .real := rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate_holds_complex : rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_01Rule007OneOverQuadraticRewritingNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
