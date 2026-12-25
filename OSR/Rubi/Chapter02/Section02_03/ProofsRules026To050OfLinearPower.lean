module

public import OSR.Rubi.Chapter02.Section02_03.Lemmas
public import OSR.Rubi.Chapter02.Section02_03.StatedRules001To111AndUnreleasedRule090AndVersion4_16Rules001To061
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Syntax
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.Exponential
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open Lean.Parser.Tactic
macro_rules
| `(tactic| miscSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [RCLike K]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi02_03Rule041ExpOfQuadraticRewriting with non-degeneracy conditions (numerically checked) -/
def rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:37"
  shape := .antiderivRec; x := "x"
  body := (.pow (.var "F") (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  result := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))))) (.var "I1"))
  integrals := [("I1", (.pow (.var "F") (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) (.int 2)) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))))]
  independent := ["F", "a", "b", "c"]
  conditions := [.ne (.app2 .mul (.int 4) (.var "c")) (.int 0)]
  priority := 5500
  description := "RUBI 2.3 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:37" "2 Exponentials/2.3 Miscellaneous exponentials.m#37"

end

section
open Lean.Parser.Tactic
macro_rules
| `(tactic| miscSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [RCLike K]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting with NeQ[d, 0] (numerically checked) -/
def rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .mul (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.var "b")) (.pow (.var "d") (.int (-1)))))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9074
  description := "rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting with NeQ[d, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:32" "2 Exponentials/2.3 Miscellaneous exponentials.m#32"

/-- rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting with NeQ[d, 0] (numerically checked) -/
def rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "b") (.var "f"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int (-1))))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9088
  description := "rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting with NeQ[d, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:33" "2 Exponentials/2.3 Miscellaneous exponentials.m#33"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy with NeQ[Multiply[Add[m, 1], Power[f, 2]], 0]; NeQ[Multiply[Power[f, 2], Add[m, 1]], 0]; GtQ[F, 0] -/
def rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))) (.pow (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "f") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "d")) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "b")) (.pow (.var "d") (.int 2))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "f") (.int 2))) (.int 0),
    .ne (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .gt (.var "F") (.int 0)]
  priority := 9352
  description := "rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy with NeQ[Multiply[Add[m, 1], Power[f, 2]], 0]; NeQ[Multiply[Power[f, 2], Add[m, 1]], 0]; GtQ[F, 0]"
  provenance := Section02_03.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:23" "2 Exponentials/2.3 Miscellaneous exponentials.m#23"

/-- rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy with NeQ[Multiply[f, Add[m, 1]], 0]; GtQ[F, 0] -/
def rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "n")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 2),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .gt (.var "F") (.int 0)]
  priority := 9353
  description := "rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy with NeQ[Multiply[f, Add[m, 1]], 0]; GtQ[F, 0]"
  provenance := Section02_03.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:24" "2 Exponentials/2.3 Miscellaneous exponentials.m#24"

/-- rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction with NeQ[Multiply[f, Add[m, 1]], 0]; GtQ[F, 0] -/
def rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .gt (.var "F") (.int 0)]
  priority := 9354
  description := "rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction with NeQ[Multiply[f, Add[m, 1]], 0]; GtQ[F, 0]"
  provenance := Section02_03.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:26" "2 Exponentials/2.3 Miscellaneous exponentials.m#26"

/-- rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction with NeQ[Multiply[h, Add[m, 1]], 0]; GtQ[F, 0] -/
def rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.var "F") (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1))))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.int (-1)))))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "h", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .gt (.var "F") (.int 0)]
  priority := 9355
  description := "rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction with NeQ[Multiply[h, Add[m, 1]], 0]; GtQ[F, 0]"
  provenance := Section02_03.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:35" "2 Exponentials/2.3 Miscellaneous exponentials.m#35"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) (hlnF : ∀ z : 𝕜, I.lt 0 z → I.lnDefined z) :
    ReductionHolds I "x" rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.conditions rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.body rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.result rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hFl : I.lnDefined (env "F") := by
    have h := hc (.gt (.var "F") (.int 0)) (by simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    exact hlnF _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro h; have := hint 2 (by norm_num); push_cast at this; rw [h, norm_zero] at this; linarith
  have gm := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ek1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have ek2 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "f") (.int 2))) (.int 0)) (by simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hv0 : env "f" ≠ 0 := by tauto
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← h_m]; tauto
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.body →
      (env "e" + env "f" * w) ≠ 0 ∧ ∃ N : ℤ, I.toInt? (env "a" + env "b" * (env "c" + env "d" * w) ^ 2) = some N ∧ (N < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, Defined, eval, hk_m, hk0, Toolkit.toInt_two] at h
    first | exact h | tauto | (trace_state; sorry)
  obtain ⟨hu0, N0, hN0, hNF⟩ := hBody t hF.self_of_nhds
  rcases eq_or_ne (env "d") 0 with hd | hd0
  · have hNa : I.toInt? (env "a" + env "b" * env "c" ^ 2) = some N0 := by simpa [hd] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      · obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
        simp [Defined, eval, hk_m, em1, em2, Toolkit.toInt_two, h1, hN, hNF', hk1]
        first | done | tauto | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, em1, ek1, Toolkit.toInt_two, h1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto | (trace_state; sorry)
    · simp only [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
      obtain ⟨hΦ1, hΦ2⟩ := hΦ
      have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w + 0 * Φ "I2" w := by
        funext w
        simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, em1, em2, Toolkit.toInt_two, ek1, ek2, hd, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, eval, hk_m, em1, em2, Toolkit.toInt_two, hd, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine ((((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).add (hΦ2.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring
  · have hev : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "a" + env "b" * (env "c" + env "d" * w) ^ 2 = n := by
      filter_upwards [hF] with w hw
      obtain ⟨-, N, hN, -⟩ := hBody w hw
      exact ⟨N, (I.toInt?_eq _ _).1 hN⟩
    have hdz := Toolkit.eventually_deriv_eq_zero_of_eventually_int hint (g := fun w => env "a" + env "b" * (env "c" + env "d" * w) ^ 2)
      (g' := fun w => env "b" * ((2 : ℕ) * (env "c" + env "d" * w) ^ (2 - 1) * env "d"))
      (Eventually.of_forall fun w => by
        have hl : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") w := by
          simpa using ((hasDerivAt_id w).const_mul (env "d")).const_add (env "c")
        exact (hl.pow 2).const_mul _ |>.const_add _) hev
    have hb0 : env "b" = 0 := by
      obtain ⟨w, hwt, hw⟩ := Toolkit.exists_ne_of_eventually hdz
      have ht := hdz.self_of_nhds
      by_contra hb
      have key : ∀ z, env "c" + env "d" * z = 0 → env "c" + env "d" * z = 0 := by
        intro z hz
        exact hz
      have e1 := key t (by simpa [hb, hd0, h2] using ht)
      have e2 := key w (by simpa [hb, hd0, h2] using hw)
      apply hwt
      have : env "d" * (w - t) = 0 := by linear_combination e2 - e1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hd0
      · exact sub_eq_zero.1 h
    have hNa : I.toInt? (env "a") = some N0 := by simpa [hb0] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
      · obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
        simp [Defined, eval, hk_m, em1, em2, Toolkit.toInt_two, h1, hN, hNF', hk1]
        first | done | tauto | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, em1, ek1, Toolkit.toInt_two, h1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto | (trace_state; sorry)
    · simp only [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
      obtain ⟨hΦ1, hΦ2⟩ := hΦ
      have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w + 0 * Φ "I2" w := by
        funext w
        simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, em1, em2, Toolkit.toInt_two, ek1, ek2, hb0, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, eval, hk_m, em1, em2, Toolkit.toInt_two, hb0, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine ((((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).add (hΦ2.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) (hlnF : ∀ z : 𝕜, I.lt 0 z → I.lnDefined z) :
    ReductionHolds I "x" rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.conditions rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.body rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.result rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hFl : I.lnDefined (env "F") := by
    have h := hc (.gt (.var "F") (.int 0)) (by simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    exact hlnF _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro h; have := hint 2 (by norm_num); push_cast at this; rw [h, norm_zero] at this; linarith
  have gm := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ek1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have ek2 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hv0 : env "f" ≠ 0 := by tauto
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← h_m]; tauto
  have gn := hc (.gt (.var "n") (.int 2)) (by simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : 2 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hjne : j - 1 ≠ 0 := by omega
  have hjk : (j : 𝕜) ≠ 0 := by
    intro h; have := hint j (by omega); rw [h, norm_zero] at this; linarith
  have en1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have en1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.body →
      (env "e" + env "f" * w) ≠ 0 ∧ ∃ N : ℤ, I.toInt? (env "a" + env "b" * (env "c" + env "d" * w) ^ j) = some N ∧ (N < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, Defined, eval, hk_m, hk0, hk_n, hj0] at h
    first | exact h | tauto | (trace_state; sorry)
  obtain ⟨hu0, N0, hN0, hNF⟩ := hBody t hF.self_of_nhds
  rcases eq_or_ne (env "d") 0 with hd | hd0
  · have hNa : I.toInt? (env "a" + env "b" * env "c" ^ j) = some N0 := by simpa [hd] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_n, em1, en1, en1', hj1, h1, hN, hNF', hk1]
      first | done | tauto | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_n, em1, ek1, h1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto | (trace_state; sorry)
    · simp only [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ1 := hΦ
      have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
        funext w
        simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_n, em1, en1, en1', ek1, ek2, hd, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, eval, hk_m, hk_n, em1, en1, en1', hd, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring
  · have hev : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "a" + env "b" * (env "c" + env "d" * w) ^ j = n := by
      filter_upwards [hF] with w hw
      obtain ⟨-, N, hN, -⟩ := hBody w hw
      exact ⟨N, (I.toInt?_eq _ _).1 hN⟩
    have hdz := Toolkit.eventually_deriv_eq_zero_of_eventually_int hint (g := fun w => env "a" + env "b" * (env "c" + env "d" * w) ^ j)
      (g' := fun w => env "b" * ((j : 𝕜) * (env "c" + env "d" * w) ^ (j - 1) * env "d"))
      (Eventually.of_forall fun w => by
        have hl : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") w := by
          simpa using ((hasDerivAt_id w).const_mul (env "d")).const_add (env "c")
        exact ((hasDerivAt_zpow j _ (Or.inr (by omega))).comp w hl).const_mul _ |>.const_add _) hev
    have hb0 : env "b" = 0 := by
      obtain ⟨w, hwt, hw⟩ := Toolkit.exists_ne_of_eventually hdz
      have ht := hdz.self_of_nhds
      by_contra hb
      have key : ∀ z, env "c" + env "d" * z = 0 → env "c" + env "d" * z = 0 := by
        intro z hz
        exact hz
      have e1 := key t (by simpa [hb, hd0, hjk, zpow_eq_zero_iff hjne] using ht)
      have e2 := key w (by simpa [hb, hd0, hjk, zpow_eq_zero_iff hjne] using hw)
      apply hwt
      have : env "d" * (w - t) = 0 := by linear_combination e2 - e1
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hd0
      · exact sub_eq_zero.1 h
    have hNa : I.toInt? (env "a") = some N0 := by simpa [hb0] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [Defined, eval, hk_m, hk_n, em1, en1, en1', hj1, h1, hN, hNF', hk1]
      first | done | tauto | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      obtain ⟨h1, N, hN, hNF'⟩ := hBody w hw
      simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_n, em1, ek1, h1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto | (trace_state; sorry)
    · simp only [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ1 := hΦ
      have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
        funext w
        simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_n, em1, en1, en1', ek1, ek2, hb0, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, eval, hk_m, hk_n, em1, en1, en1', hb0, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) (hlnF : ∀ z : 𝕜, I.lt 0 z → I.lnDefined z) :
    ReductionHolds I "x" rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.conditions rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.body rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.result rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hFl : I.lnDefined (env "F") := by
    have h := hc (.gt (.var "F") (.int 0)) (by simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    exact hlnF _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro h; have := hint 2 (by norm_num); push_cast at this; rw [h, norm_zero] at this; linarith
  have gm := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ek1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have ek2 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hv0 : env "f" ≠ 0 := by tauto
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← h_m]; tauto
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.body →
      (env "e" + env "f" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ ∃ N : ℤ, I.toInt? (env "a" + env "b" * (env "c" + env "d" * w)⁻¹) = some N ∧ (N < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, Defined, eval, hk_m, hk0, Toolkit.toInt_neg_one] at h
    first | exact h | tauto | (trace_state; sorry)
  obtain ⟨hu0, hc0, N0, hN0, hNF⟩ := hBody t hF.self_of_nhds
  rcases eq_or_ne (env "d") 0 with hd | hd0
  · have hNa : I.toInt? (env "a" + env "b" * (env "c")⁻¹) = some N0 := by simpa [hd] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      filter_upwards [hF] with w hw
      obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
      simp [Defined, eval, hk_m, em1, Toolkit.toInt_neg_one, Toolkit.toInt_two, h1, hc1, hN, hNF', hk1]
      first | done | tauto | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
      simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, em1, ek1, h1, hc1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto | (trace_state; sorry)
    · simp only [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ1 := hΦ
      have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
        funext w
        simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, em1, ek1, ek2, hd, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, eval, hk_m, em1, hd, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring
  · have hgd : HasDerivAt (fun w => env "a" + env "b" * (env "c" + env "d" * w)⁻¹)
        (env "b" * (-(env "d") / (env "c" + env "d" * t) ^ 2)) t := by
      have hl : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
      exact ((hl.inv hc0).const_mul _).const_add _
    have hev : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "a" + env "b" * (env "c" + env "d" * w)⁻¹ = n := by
      filter_upwards [hF] with w hw
      obtain ⟨-, -, N, hN, -⟩ := hBody w hw
      exact ⟨N, (I.toInt?_eq _ _).1 hN⟩
    have hb0 : env "b" = 0 := by
      have h0 := Toolkit.deriv_eq_zero_of_eventually_eq hgd (Toolkit.eventually_eq_of_eventually_int_of_norm hint hgd.continuousAt hev)
      simpa [hd0, hc0] using h0
    have hNa : I.toInt? (env "a") = some N0 := by simpa [hb0] using hN0
    refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · simp only [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
      subst hi
      filter_upwards [hF] with w hw
      obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
      simp [Defined, eval, hk_m, em1, Toolkit.toInt_neg_one, Toolkit.toInt_two, h1, hc1, hN, hNF', hk1]
      first | done | tauto | (trace_state; sorry)
    · filter_upwards [hF] with w hw
      obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
      simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, em1, ek1, h1, hc1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
      first | done | tauto | (trace_state; sorry)
    · simp only [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ1 := hΦ
      have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.result) =
          fun w => (env "e" + env "f" * w) ^ (k + 1) * env "F" ^ N0 * (env "f" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
        funext w
        simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, em1, ek1, ek2, hb0, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
        try first | ring1 | (field_simp; done) | (field_simp; ring1)
      have hEF : eval I (Function.update env "x" t) rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.body = (env "e" + env "f" * t) ^ k * env "F" ^ N0 := by
        simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, eval, hk_m, em1, hb0, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
      rw [hfun, hEF]
      have hl : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
        simpa using ((hasDerivAt_id t).const_mul (env "f")).const_add (env "e")
      have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
      refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
      simp only [Function.comp_def, add_sub_cancel_right]
      push_cast
      field_simp
      ring

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) (hlnF : ∀ z : 𝕜, I.lt 0 z → I.lnDefined z) :
    ReductionHolds I "x" rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.conditions rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.body rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.result rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hFl : I.lnDefined (env "F") := by
    have h := hc (.gt (.var "F") (.int 0)) (by simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    exact hlnF _ (by simpa using h)
  have h2 : (2 : 𝕜) ≠ 0 := by
    intro h; have := hint 2 (by norm_num); push_cast at this; rw [h, norm_zero] at this; linarith
  have gm := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, Defined, eval, hk_m] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hk : k < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m] at gm; exact ord _ _ (by simpa using gm)
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have em2 : I.toInt? (env "m" + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ek1 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have ek2 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hA := hc (.ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA
  have hv0 : env "h" ≠ 0 := by tauto
  have hm1 : (k : 𝕜) + 1 ≠ 0 := by rw [← h_m]; tauto
  have hbc : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    intro h0; apply h; linear_combination h0
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.body →
      (env "g" + env "h" * w) ≠ 0 ∧ (env "c" + env "d" * w) ≠ 0 ∧ ∃ N : ℤ, I.toInt? (env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) = some N ∧ (N < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, Defined, eval, hk_m, hk0, Toolkit.toInt_neg_one] at h
    first | exact h | tauto | (trace_state; sorry)
  obtain ⟨hu0, hc0, N0, hN0, hNF⟩ := hBody t hF.self_of_nhds
  have hgd : HasDerivAt (fun w => env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹)
      (env "f" * (env "b" * env "c" - env "a" * env "d") / (env "c" + env "d" * t) ^ 2) t := by
    have hl : HasDerivAt (fun w => env "c" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")
    have hab : HasDerivAt (fun w => env "a" + env "b" * w) (env "b") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "b")).const_add (env "a")
    refine (((hab.const_mul (env "f")).mul (hl.inv hc0)).const_add (env "e")).congr_deriv ?_
    simp only [Pi.inv_apply]
    field_simp
    ring
  have hev : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹ = n := by
    filter_upwards [hF] with w hw
    obtain ⟨-, -, N, hN, -⟩ := hBody w hw
    exact ⟨N, (I.toInt?_eq _ _).1 hN⟩
  have hf0 : env "f" = 0 := by
    have h0 := Toolkit.deriv_eq_zero_of_eventually_eq hgd (Toolkit.eventually_eq_of_eventually_int_of_norm hint hgd.continuousAt hev)
    simpa [hbc, hc0] using h0
  have hNa : I.toInt? (env "e") = some N0 := by simpa [hf0] using hN0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
    simp [Defined, eval, hk_m, em1, Toolkit.toInt_neg_one, Toolkit.toInt_two, h1, hc1, hN, hNF', hk1]
    first | done | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, hc1, N, hN, hNF'⟩ := hBody w hw
    simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, em1, ek1, h1, hc1, hN, hNF', hk1, hv0, hm1, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, hFl]
    first | done | tauto | (trace_state; sorry)
  · simp only [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.result) =
        fun w => (env "g" + env "h" * w) ^ (k + 1) * env "F" ^ N0 * (env "h" * ((k : 𝕜) + 1))⁻¹ + 0 * Φ "I1" w := by
      funext w
      simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, em1, ek1, ek2, hf0, hNa, h_m, Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | (field_simp; done) | (field_simp; ring1)
    have hEF : eval I (Function.update env "x" t) rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.body = (env "g" + env "h" * t) ^ k * env "F" ^ N0 := by
      simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, eval, hk_m, em1, hf0, hNa, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    rw [hfun, hEF]
    have hl : HasDerivAt (fun w => (env "g" + env "h" * w)) (env "h") t := by
      simpa using ((hasDerivAt_id t).const_mul (env "h")).const_add (env "g")
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hu0)).comp t hl
    refine (((hP.mul_const (env "F" ^ N0)).mul_const _).add (hΦ1.const_mul 0)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    push_cast
    field_simp
    ring

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_real_integer_exponents : rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.Holds .real :=
  rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Toolkit.one_le_norm_intCast_real (fun _ h => h)

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.Holds .complex :=
  rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Toolkit.one_le_norm_intCast_complex (fun _ h => by
    intro hz; rw [hz] at h; exact lt_irrefl _ h.2.2)

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_real_integer_exponents : rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.Holds .real :=
  rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Toolkit.one_le_norm_intCast_real (fun _ h => h)

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.Holds .complex :=
  rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Toolkit.one_le_norm_intCast_complex (fun _ h => by
    intro hz; rw [hz] at h; exact lt_irrefl _ h.2.2)

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_real_integer_exponents : rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.Holds .real :=
  rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Toolkit.one_le_norm_intCast_real (fun _ h => h)

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_complex_integer_exponents : rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.Holds .complex :=
  rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Toolkit.one_le_norm_intCast_complex (fun _ h => by
    intro hz; rw [hz] at h; exact lt_irrefl _ h.2.2)

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_real_integer_exponents : rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.Holds .real :=
  rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Toolkit.one_le_norm_intCast_real (fun _ h => h)

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_complex_integer_exponents : rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.Holds .complex :=
  rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Toolkit.one_le_norm_intCast_complex (fun _ h => by
    intro hz; rw [hz] at h; exact lt_irrefl _ h.2.2)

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **2.3 #32** with `d ≠ 0`: when `b c = a d`, `(a + b x) / (c + d x) = b / d`. -/
theorem rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.conditions rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.body rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.result rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hcnd : env "b" * env "c" + -1 * env "a" * env "d" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval] at h
    linear_combination h
  have hX : ∀ w, env "c" + env "d" * w ≠ 0 →
      env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹ = env "e" + env "f" * env "b" * (env "d")⁻¹ := by
    intro w hw
    have hC := mul_inv_cancel₀ hw
    have hdd := mul_inv_cancel₀ hd0
    generalize (env "c" + env "d" * w)⁻¹ = Ci at hC ⊢
    generalize (env "d")⁻¹ = di at hdd ⊢
    linear_combination env "f" * (-(Ci * di) * hcnd - (env "a" + env "b" * w) * Ci * hdd + env "b" * di * hC)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, hkm] at h
  have h0 := hF.self_of_nhds
  simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, hkm, Toolkit.toInt_neg_one] at h0
  obtain ⟨-, hc0, N, hN, hNF⟩ := h0
  rw [hX t hc0] at hN
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.body →
      (k < 0 → env "g" + env "h" * w ≠ 0) := by
    intro w h
    simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, hkm, Toolkit.toInt_neg_one] at h
    exact h.1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, hkm]
    exact hD w hw
  · exact Eventually.of_forall fun w => by
      simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd0]
      first | exact ⟨N, hN, hNF⟩ | (refine ⟨N, ?_, hNF⟩; simpa using hN)
  · simp only [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "g" + env "h" * t) ^ k) t := by
      convert hΦ using 1
      simp [eval, hkm]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.result) =
        fun w => env "F" ^ N * Φ "I1" w := by
      funext w
      simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      first | (left; rfl) | (left; simp) | (left; split <;> simp_all)
    rw [hfun]
    refine (hΦ'.const_mul _).congr_deriv ?_
    simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, eval, hkm, Toolkit.toInt_neg_one]
    rw [hX t hc0, hN]
    exact mul_comm _ _

/-- **2.3 #33** with `d ≠ 0`: `e + f (a + b x)/(c + d x) = (d e + b f)/d - f (b c - a d)/(d (c + d x))`. -/
theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.conditions rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.body rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.result rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hX : ∀ w, env "c" + env "d" * w ≠ 0 →
      (env "d" * env "e" + env "b" * env "f") * (env "d")⁻¹ +
          -1 * env "f" * (env "b" * env "c" + -1 * env "a" * env "d") * (env "d" * (env "c" + env "d" * w))⁻¹ =
        env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹ := by
    intro w hw
    rw [mul_inv]
    have hC := mul_inv_cancel₀ hw
    have hdd := mul_inv_cancel₀ hd0
    generalize (env "c" + env "d" * w)⁻¹ = Ci at hC ⊢
    generalize (env "d")⁻¹ = di at hdd ⊢
    linear_combination env "e" * hdd + env "f" * (-(env "b" * di) * hC + (env "a" + env "b" * w) * Ci * hdd)
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, hkm] at h
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.body →
      (k < 0 → env "g" + env "h" * w ≠ 0) ∧ env "c" + env "d" * w ≠ 0 ∧
        ∃ n, I.toInt? (env "e" + env "f" * (env "a" + env "b" * w) * (env "c" + env "d" * w)⁻¹) = some n ∧
          (n < 0 → env "F" ≠ 0) := by
    intro w h
    simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, hkm, Toolkit.toInt_neg_one] at h
    exact h
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, N, hN, hNF⟩ := hD w hw
    rw [← hX w h2] at hN
    simp [Defined, eval, hkm, Toolkit.toInt_neg_one, hd0, h2]
    first | exact ⟨h1, N, hN, hNF⟩ | (refine ⟨h1, N, ?_, hNF⟩; simpa using hN) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.integrals.map (·.1)) Φ "x" w) rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.result) =
        Φ "I1" := by
      funext w
      simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, eval, hkm, Toolkit.toInt_neg_one]
    have key : (env "d" * env "e" + env "b" * env "f") * (env "d")⁻¹ +
        -(env "f" * (env "b" * env "c" + -(env "a" * env "d")) * ((env "c" + env "d" * t)⁻¹ * (env "d")⁻¹)) =
        env "e" + env "f" * (env "a" + env "b" * t) * (env "c" + env "d" * t)⁻¹ := by
      have h := hX t ht.2.1
      rw [mul_inv] at h
      linear_combination h
    left
    rw [key]

theorem rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real_integer_exponents : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.Holds .real :=
  rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_complex_integer_exponents : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.Holds .complex :=
  rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real_integer_exponents : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.Holds .real :=
  rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_complex_integer_exponents : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.Holds .complex :=
  rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting _root_.OSR.Rubi.rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting
  _root_.OSR.Rubi.rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy
  _root_.OSR.Rubi.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy _root_.OSR.Rubi.rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy _root_.OSR.Rubi.rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction
  _root_.OSR.Rubi.rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction _root_.OSR.Rubi.rubi02_03Rule041ExpOfQuadraticRewriting _root_.OSR.Rubi.rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewriting
  _root_.OSR.Rubi.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #32: `(a + b x) / (c + d x)` is constant when `b c = a d`. -/
theorem rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.conditions
      rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.body
      rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.result rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hr, hd⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have e1 (x : 𝕜) (h : c + d * x ≠ 0) :
      e + f * (a + b * x) * (c + d * x)⁻¹ = e + f * b * d⁻¹ := by
    have h2 : (a + b * x) * (c + d * x)⁻¹ = b * d⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h hd]
      linear_combination -hr
    rw [mul_assoc, h2, mul_assoc]
  have hC0 := ne t hC.self_of_nhds
  have hU0 := hU.self_of_nhds
  rw [e1 t hC0] at hU0 ⊢
  refine ⟨hX, fun Φ h1 => ⟨⟨Or.inl hd, hU0⟩, ?_⟩⟩
  exact (h1.const_mul _).congr_deriv (mul_comm _ _)

theorem rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_complex : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #33: `(a + b x) / (c + d x) = b / d - (b c - a d) / (d (c + d x))`. -/
theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.conditions
      rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.body
      rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.result rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, hd⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have e1 (x : 𝕜) (h : c + d * x ≠ 0) : e + f * (a + b * x) * (c + d * x)⁻¹ =
      (d * e + b * f) * d⁻¹ + -(f * (b * c + -(a * d)) * (d * (c + d * x))⁻¹) := by
    generalize hz : c + d * x = z at *
    field_simp
    subst hz
    ring
  refine ⟨⟨hX, ⟨Or.inl hd, hC.mono fun x h => Or.inl ⟨hd, ne x h⟩⟩,
    (hC.and hU).mono fun x h => e1 x (ne x h.1) ▸ h.2⟩, fun Φ h1 => ?_⟩
  rw [e1 t (ne t hC.self_of_nhds)]
  exact h1

theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_complex : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #23: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^2)`. -/
theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.conditions
      rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.body
      rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.result rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, ⟨hm, hf⟩, -, hF0⟩ := hcs
  obtain ⟨hX, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hf0 : f ≠ 0 := fun h => hf (by rw [h]; ring)
  refine ⟨⟨⟨hXi, hU⟩, hX.mono fun x h => K.defined_add_two h, hU⟩, fun Φ h1 h2 =>
    ⟨⟨⟨⟨hXi, hU⟩, Or.inl ⟨hm, hf⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).const_mul f).mul (Toolkit.hasDerivAt_const_base_pow_comp hD
    (((Toolkit.hasDerivAt_linear_sq c d t).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_two m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize hz : e + f * t = z at hX0 ⊢
  field_simp
  subst hz
  push_cast
  ring

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_real : rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section02_03.real_hasDerivAt_exponential_of_pos

theorem rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_complex : rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section02_03.complex_hasDerivAt_exponential_of_pos

omit [CharZero 𝕜] in
/-- #24: raising the exponent of `e + f x` beside `F^(a + b (c + d x)^n)`. -/
theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.conditions
      rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.body
      rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.result rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨hf, hm⟩, hF0⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hXi, hC.mono fun x h => K.defined_add_neg_one h⟩, hC, hU⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl ⟨hf, hm⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).mul (Toolkit.hasDerivAt_const_base_pow_comp hD
    (((K.hasDerivAt_affine_pow_div hC.self_of_nhds).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_neg_one n hC0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize P.pow (c + d * t) n = W
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_real : rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section02_03.real_hasDerivAt_exponential_of_pos

theorem rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_complex : rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section02_03.complex_hasDerivAt_exponential_of_pos

omit [CharZero 𝕜] in
/-- #26: raising the exponent of `e + f x` beside `F^(a + b / (c + d x))`. -/
theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.conditions
      rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.body
      rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.result rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨hf, hm⟩, hF0⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have hC0 := ne t hC.self_of_nhds
  refine ⟨⟨⟨hXi, hC, hU⟩, hC.mono fun x h => Or.inl (pow_ne_zero 2 (ne x h))⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl ⟨hf, hm⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).mul (Toolkit.hasDerivAt_const_base_pow_comp hD
    ((((Toolkit.hasDerivAt_const_add_mul_variable c d t).inv hC0).const_mul b).const_add a))).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (e + f * t) m = V
  generalize e + f * t = z at hX0 ⊢
  generalize c + d * t = w at hC0 ⊢
  field_simp
  ring

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_real : rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section02_03.real_hasDerivAt_exponential_of_pos

theorem rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_complex : rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section02_03.complex_hasDerivAt_exponential_of_pos

omit [CharZero 𝕜] in
/-- #35: raising the exponent of `g + h x` beside `F^(e + f (a + b x) / (c + d x))`. -/
theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (expo : ∀ F : 𝕜, I.lt 0 F → I.lnDefined F ∧ ∀ p, P.powDefined F p ∧
      HasDerivAt (fun q => P.pow F q) (P.pow F p * I.ln F) p) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.conditions
      rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.body
      rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.result rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨hf, hm⟩, hF0⟩ := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  obtain ⟨hL, hD⟩ := expo F hF0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have hC0 := ne t hC.self_of_nhds
  refine ⟨⟨⟨hXi, hC, hU⟩, hC.mono fun x h => Or.inl (pow_ne_zero 2 (ne x h))⟩, fun Φ h1 =>
    ⟨⟨⟨⟨hXi, hC, hU⟩, Or.inl ⟨hf, hm⟩⟩, hL, Or.inl ⟨hf, hm⟩⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hXi.self_of_nhds).mul (Toolkit.hasDerivAt_const_base_pow_comp hD
    ((((Toolkit.hasDerivAt_const_add_mul_variable a b t).const_mul f).mul
      ((Toolkit.hasDerivAt_const_add_mul_variable c d t).inv hC0)).const_add e))).mul_const _).add
      (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [K.pow_add_one m hX0]
  generalize P.pow F _ = U
  generalize P.pow (g + h * t) m = V
  generalize g + h * t = z at hX0 ⊢
  generalize hw : c + d * t = w at hC0 ⊢
  field_simp
  subst hw
  ring

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_real : rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section02_03.real_hasDerivAt_exponential_of_pos

theorem rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_complex : rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section02_03.complex_hasDerivAt_exponential_of_pos

/-- #37: completing the square in `F^(a + b x + c x^2)`. -/
theorem rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (rigid : ∀ (F : 𝕜) (q : 𝕜 → 𝕜) (t : 𝕜), ContinuousAt q t →
      (∀ᶠ v in 𝓝 t, P.powDefined F (q v)) →
        (I.lnDefined F ∧ ∀ p, P.powDefined F p) ∨ ∀ᶠ v in 𝓝 t, q v = q t)
    (laws : ∀ F : 𝕜, (I.lnDefined F → F ≠ 0 ∧ (∀ p, P.pow F p ≠ 0) ∧
      (∀ (s : 𝕜) (k : ℤ), P.pow F (s * k) = P.pow F s ^ k) ∧
      ∀ G, I.lnDefined G → ∀ p q r, q * I.ln G = r * I.ln F →
        P.pow G (p + q) = P.pow G p * P.pow F r) ∧
      ∀ p, P.powDefined F p → P.powDefined F (-p)) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate.conditions
      rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate.body
      rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate.result rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hL, hp⟩ := (rigid F (fun v => a + b * v + c * v ^ 2) t (by fun_prop) hF).resolve_right
    fun h => hcs (Toolkit.leading_coefficient_eq_zero_of_eventually_const h)
  refine ⟨⟨Or.inl hcs, Eventually.of_forall fun x => hp _⟩, fun Φ h1 =>
    ⟨⟨Or.inl hcs, hp _⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [← ((laws F).1 hL).2.2.2 F hL _ _ _ rfl]
  congr 1
  field_simp
  ring

theorem rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_real : rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section02_03.real_powDefined_forall_or_exponent_eventually_constant Section02_03.real_exponential_base_laws

theorem rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_complex : rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section02_03.complex_powDefined_forall_or_exponent_eventually_constant
    Section02_03.complex_exponential_base_laws

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #27: rewriting as the same integral. -/
theorem rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated.conditions
      rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated.body rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated.result
      rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated_holds_real : rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated.HoldsForAllExponents .real :=
  rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated_holds_complex : rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi02_03Rule031ExpOfBinomialInLinearOverLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 2.3 #46: rewriting as the same integral. -/
theorem rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated.conditions
      rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated.body rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated.result
      rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "m" = m at *
  simp only [K.pow_two] at *
  tauto

theorem rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated_holds_real : rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated_holds_complex : rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated.HoldsForAllExponents .complex :=
  rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi23r25` with the condition `f ≠ 0`. -/
def rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate : CalculusRule :=
  { rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion with
    id := rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #25: splitting into two integrals. -/
theorem rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate.conditions
      rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate.body
        rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate.result
      rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate, rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∧ ¬e + f * x = 0 ∨ P.powDefined
    ((c + d * x) * (e + f * x)) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  generalize P.pow F (a + b * (c + d * t)⁻¹) = W1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : d * e + -(c * f) = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_real : rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate.HoldsForAllExponents .real
  :=
  rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_complex : rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi23r34` with the condition `h ≠ 0`. -/
def rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate : CalculusRule :=
  { rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion with
    id := rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "h"))) (.int 0)] ++ [.ne (.var "h") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #34: splitting into two integrals. -/
theorem rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate.conditions
      rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate.body
        rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate.result
      rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate, rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∧ ¬g + h * x = 0 ∨ P.powDefined
    ((c + d * x) * (g + h * x)) (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  generalize P.pow F (e + f * (a + b * t) * (c + d * t)⁻¹) = W1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : g + h * t = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : d * g + -(c * h) = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz3
  grind

theorem rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_real : rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate.HoldsForAllExponents .real
  :=
  rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_complex : rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi02_03Rule042ExpOfQuadraticUnevaluated_holds_real : rubi02_03Rule042ExpOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi02_03Rule042ExpOfQuadraticUnevaluated_holds_complex : rubi02_03Rule042ExpOfQuadraticUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.conditions rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.body rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.result rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d at *
  obtain ⟨H1, -, Ho1, Ho2, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := e + f * x) (e := m + -1 * 1) (r := P.pow (e + f * x) m * (e + f
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := m + -1 * 1 + -1) (r := P.pow (e + f * x) m * ((e + f
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := m + -1 * 2) (r := P.pow (e + f * x) m * ((e + f
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : b * d ^ 2 ≠ 0 := by
    rw [show b * d ^ 2 = b * d ^ 2 by ring]
    exact mul_ne_zero (H3) (pow_ne_zero _ H4)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a + b * c ^ 2) (2 * b * c * d) (b * d ^ 2) x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr hn1)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H5))
  have hn3 : 2 * b * d ^ 2 * I.ln F ≠ 0 := by
    rw [show 2 * b * d ^ 2 * I.ln F = 2 * b * I.ln F * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn2)) (pow_ne_zero _ H4)
  refine ⟨⟨⟨hp1.1, H7⟩, hp3.1, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, hb1, hn3⟩, H4⟩, hb1, hn3⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ?_⟩
  have hx1 : e + f * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (e + f * x) m = X1 at *
  generalize P.pow F (a + b * (c + d * x) ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : e + f * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_real : rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.HoldsForAllExponents .real := rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_complex : rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction.HoldsForAllExponents .complex := rubi02_03Rule026LinearPowerTimesExpOfQuadraticBinomialInLinearReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

theorem rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction.conditions rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction.body rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction.result rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H3)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H4))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, hb1, hn2⟩, hb1, hn2⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction_holds_real : rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .real := rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction_holds_complex : rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .complex := rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

theorem rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy.conditions rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy.body
        rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy.result rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H3)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H4))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, hb1, hn2⟩, hb1, hn2⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy_holds_real : rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
    rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy_holds_complex : rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
    rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy_holds_of_laws InterpretationLaws.complex (.complex .none)

theorem rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction.conditions rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction.body rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction.result rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e
      * x) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H3)
  have hn3 : e ^ 2 * (m + 1) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) = (m + 1) * e ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H1)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, hn2⟩, hb1, hn3⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction_holds_real : rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .real := rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.real .real
    (.real .none)

theorem rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction_holds_complex : rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .complex :=
    rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.complex .complex (.complex .none)

theorem rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy.conditions rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy.body
        rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy.result rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e
      * x) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H3)
  have hn3 : e ^ 2 * (m + 1) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) = (m + 1) * e ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H1)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, hn2⟩, hb1, hn3⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy_holds_real : rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
    rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy_holds_of_laws InterpretationLaws.real .real (.real .none)

theorem rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy_holds_complex : rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy.HoldsForAllExponents .complex :=
    rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy_holds_of_laws InterpretationLaws.complex .complex (.complex .none)

theorem rubi02_03Rule047LinearTimesExpOfQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule047LinearTimesExpOfQuadraticReduction.conditions rubi02_03Rule047LinearTimesExpOfQuadraticReduction.body rubi02_03Rule047LinearTimesExpOfQuadraticReduction.result rubi02_03Rule047LinearTimesExpOfQuadraticReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule047LinearTimesExpOfQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule047LinearTimesExpOfQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "F" = F, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨hb1, hb1p⟩ := K.defined F a b c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv) (Or.inr H4)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H5))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨hF, ⟨⟨⟨hF, hb1, hn2⟩, mul_ne_zero (by norm_num) (H4)⟩, fun h => absurd h (by decide),
      ⟨fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      ?_⟩
  generalize P.pow F (a + b * x + c * x ^ 2) = X1 at *
  generalize I.ln F = X2 at *
  field_simp
  ring

theorem rubi02_03Rule047LinearTimesExpOfQuadraticReduction_holds_real : rubi02_03Rule047LinearTimesExpOfQuadraticReduction.HoldsForAllExponents .real := rubi02_03Rule047LinearTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_03Rule047LinearTimesExpOfQuadraticReduction_holds_complex : rubi02_03Rule047LinearTimesExpOfQuadraticReduction.HoldsForAllExponents .complex := rubi02_03Rule047LinearTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

theorem rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction.conditions rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction.body rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction.result rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  obtain ⟨hb1, hb1p⟩ := K.defined F a b c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H4)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H5))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨⟨⟨hp1.1, H7⟩, hp3.1, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, hb1, hn2⟩, mul_ne_zero (by norm_num) (H4)⟩,
      hb1, hn2⟩, ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + b * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction_holds_real : rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .real := rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction_holds_complex : rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .complex := rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

theorem rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction.conditions rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction.body rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction.result rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e
      * x) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  obtain ⟨hb1, hb1p⟩ := K.defined F a b c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H4)
  have hn3 : e ^ 2 * (m + 1) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) = (m + 1) * e ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H2)
  refine ⟨⟨⟨hp1.1, H7⟩, hp3.1, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, hn2⟩, hb1, hn3⟩, hb1, hn3⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + b * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction_holds_real : rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .real := rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.real .real
    (.real .none)

theorem rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction_holds_complex : rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .complex :=
    rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.complex .complex (.complex .none)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion_holds_complex : rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion, rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion_holds_real : rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansion, rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi02_03Rule029ExpOfBinomialInLinearOverLinearExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting_holds_complex_integer_exponents : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting, rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate]) (by simp)
    rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting_holds_complex : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting, rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate]) (by simp)
    rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting_holds_real : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting, rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate]) (by simp)
    rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting_holds_real_integer_exponents : rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting, rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate]) (by simp)
    rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting_holds_complex : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting, rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate]) (by simp)
    rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting_holds_real : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting, rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate]) (by simp)
    rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion_holds_complex : rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion, rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion_holds_real : rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansion, rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate]) (by simp)
    rubi02_03Rule038ExpOfLinearInLinearOverLinearExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi02_03Rule041ExpOfQuadraticRewriting_holds_complex : rubi02_03Rule041ExpOfQuadraticRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi02_03Rule041ExpOfQuadraticRewriting, rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "c") (.int 0)) (by simp [rubi02_03Rule041ExpOfQuadraticRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi02_03Rule041ExpOfQuadraticRewriting_holds_real : rubi02_03Rule041ExpOfQuadraticRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate) rfl [(.ne (.app2 .mul (.int 4) (.var "c")) (.int 0))]
    (by simp [rubi02_03Rule041ExpOfQuadraticRewriting, rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "c") (.int 0)) (by simp [rubi02_03Rule041ExpOfQuadraticRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi02_03Rule041ExpOfQuadraticRewritingNondegenerate_holds_real
