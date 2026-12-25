module

public import OSR.Rubi.Chapter04.Section04_07_06.StatedRules001To024
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

/-- Over ℂ, a square root defined near `t` (radicand off the negative reals or zero) has its
radicand off the cut at `t` unless the radicand has a double zero there: a radicand with a
simple zero at `t` takes negative real values arbitrarily close to `t`. -/
theorem Section04_07_06.mem_slitPlane_of_eventually_mem_slitPlane_or_eq_zero {u : ℂ → ℂ} {u' t : ℂ} (hu : HasStrictDerivAt u u' t)
    (h : ∀ᶠ v in 𝓝 t, u v ∈ Complex.slitPlane ∨ u v = 0) (h0 : u t = 0 → u' ≠ 0) :
    u t ∈ Complex.slitPlane := by
  rcases h.self_of_nhds with hs | hz
  · exact hs
  · exfalso
    have hmap := hu.map_nhds_eq (h0 hz)
    have h' : ∀ᶠ w in 𝓝 (u t), w ∈ Complex.slitPlane ∨ w = 0 := by
      rw [← hmap]; exact Filter.eventually_map.2 h
    rw [hz] at h'
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h'
    have hw := hball (y := ((-(ε / 2) : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      linarith)
    rcases hw with hw | hw
    · rw [Complex.mem_slitPlane_iff] at hw
      simp at hw
      linarith
    · have : (-(ε / 2) : ℝ) = 0 := by exact_mod_cast hw
      linarith

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 10605
  description := "RUBI 4.7.6 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:19" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#19"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .cot (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 10607
  description := "RUBI 4.7.6 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:21" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#21"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 10609
  description := "RUBI 4.7.6 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:9" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#9"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 10604
  description := "RUBI 4.7.6 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:18" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#18"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.app1 .tan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sec (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 10606
  description := "RUBI 4.7.6 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:20" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#20"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.int 2))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9524
  description := "RUBI 4.7.6 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:8" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#8"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:6"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "m", "p"]
  conditions := [.eq (.var "p") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)]
  priority := 9523
  description := "RUBI 4.7.6 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:6" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#6"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))))]
  independent := ["a", "b", "c", "d", "n", "m", "p"]
  conditions := [.eq (.var "p") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.var "n")) (.int 0)]
  priority := 10608
  description := "RUBI 4.7.6 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:7" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#7"

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy with NeQ[Multiply[b, d, Add[n, 1]], 0] (numerically checked) -/
def rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9013
  description := "rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy with NeQ[Multiply[b, d, Add[n, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:16" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#16"

/-- rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction with NeQ[Multiply[b, Add[n, 1]], 0] (numerically checked) -/
def rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9026
  description := "rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction with NeQ[Multiply[b, Add[n, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:2" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#2"

/-- rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy with NeQ[Multiply[b, Add[n, 1]], 0] (numerically checked) -/
def rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.var "n"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9038
  description := "rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy with NeQ[Multiply[b, Add[n, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:1" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#1"

/-- rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction with NeQ[Multiply[b, d, Add[n, 1]], 0] (numerically checked) -/
def rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9118
  description := "rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction with NeQ[Multiply[b, d, Add[n, 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p:17" "4 Trig functions/4.7 Miscellaneous/4.7.6 (c+d x)^m trig(a+b x)^n trig(a+b x)^p.m#17"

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

theorem rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion_holds_real_integer_exponents : rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion.conditions rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion.body rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion.result rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at h2
    have := (intValue?_eq_some_iff _ _).1 hj; rw [hkp] at this h2
    have hkj : (kp : ℝ) = 2 * j := by linarith
    have hkj' : kp = 2 * j := by exact_mod_cast hkj
    have : (0 : ℝ) < kp := by
      first | linarith | nlinarith | (have := h2; positivity) | (trace_state; sorry)
    have : 0 < kp := by exact_mod_cast this
    omega
  have hq1 : ¬ kp - 2 < 0 := by omega
  have hq2 : ¬ kp < 2 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, RealFunctions.sec, RealFunctions.csc, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, RealFunctions.sec, RealFunctions.csc, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
    have hB : Real.cos (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto | (trace_state; sorry)
    rw [show Real.tan (env "a" + env "b" * t) ^ kp = Real.tan (env "a" + env "b" * t) ^ (kp - 2) * Real.tan (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize Real.tan (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [Real.tan_eq_sin_div_cos] at ⊢
    try generalize Real.cos (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sin (env "a" + env "b" * t) = S at *
    generalize Real.cos (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (-M*Q) * hrel

theorem rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion_holds_real_integer_exponents : rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion.conditions rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion.body rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion.result rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at h2
    have := (intValue?_eq_some_iff _ _).1 hj; rw [hkp] at this h2
    have hkj : (kp : ℝ) = 2 * j := by linarith
    have hkj' : kp = 2 * j := by exact_mod_cast hkj
    have : (0 : ℝ) < kp := by
      first | linarith | nlinarith | (have := h2; positivity) | (trace_state; sorry)
    have : 0 < kp := by exact_mod_cast this
    omega
  have hq1 : ¬ kp - 2 < 0 := by omega
  have hq2 : ¬ kp < 2 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, RealFunctions.sec, RealFunctions.csc, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, RealFunctions.sec, RealFunctions.csc, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
    have hB : Real.cos (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto | (trace_state; sorry)
    rw [show Real.tan (env "a" + env "b" * t) ^ kp = Real.tan (env "a" + env "b" * t) ^ (kp - 2) * Real.tan (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize Real.tan (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [Real.tan_eq_sin_div_cos] at ⊢
    try generalize Real.cos (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sin (env "a" + env "b" * t) = S at *
    generalize Real.cos (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (-M*Q/P) * hrel

theorem rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion_holds_real_integer_exponents : rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.conditions rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.body rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.result rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at h2
    have := (intValue?_eq_some_iff _ _).1 hj; rw [hkp] at this h2
    have hkj : (kp : ℝ) = 2 * j := by linarith
    have hkj' : kp = 2 * j := by exact_mod_cast hkj
    have : (0 : ℝ) < kp := by
      first | linarith | nlinarith | (have := h2; positivity) | (trace_state; sorry)
    have : 0 < kp := by exact_mod_cast this
    omega
  have hq1 : ¬ kp - 2 < 0 := by omega
  have hq2 : ¬ kp < 2 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, RealFunctions.sec, RealFunctions.csc, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_p, p3, p4, p5, RealFunctions.sec, RealFunctions.csc, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
    have hB : Real.sin (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto | (trace_state; sorry)
    rw [show Real.cot (env "a" + env "b" * t) ^ kp = Real.cot (env "a" + env "b" * t) ^ (kp - 2) * Real.cot (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize Real.cot (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [Real.cot_eq_cos_div_sin] at ⊢
    try generalize Real.sin (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sin (env "a" + env "b" * t) = S at *
    generalize Real.cos (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (-M*Q) * hrel

theorem rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion_holds_real_integer_exponents : rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.conditions rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.body rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.result rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℝ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hch : ∀ x : ℝ, Real.cosh x ≠ 0 := fun x => (Real.cosh_pos x).ne'
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + 1) = some (kn + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n2 : intValue? (env "n" + 2) = some (kn + 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n3 : intValue? (env "n" + -2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n4 : intValue? (env "n" - 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n5 : intValue? (env "n" + -1 * 2) = some (kn - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p] at h
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have p3 : intValue? (env "p" + -2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p4 : intValue? (env "p" - 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p5 : intValue? (env "p" + -1 * 2) = some (kp - 2) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp2 : 2 ≤ kp := by
    have hj := hc (.int (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1))))) (by simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at hj
    obtain ⟨j, hj⟩ := hj
    have h2 := hc (.gt (.app2 .mul (.var "p") (.pow (.int 2) (.int (-1)))) (.int 0)) (by simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, im1] at h2
    have := (intValue?_eq_some_iff _ _).1 hj; rw [hkp] at this h2
    have hkj : (kp : ℝ) = 2 * j := by linarith
    have hkj' : kp = 2 * j := by exact_mod_cast hkj
    have : (0 : ℝ) < kp := by
      first | linarith | nlinarith | (have := h2; positivity) | (trace_state; sorry)
    have : 0 < kp := by exact_mod_cast this
    omega
  have hq1 : ¬ kp - 2 < 0 := by omega
  have hq2 : ¬ kp < 2 := by omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, RealFunctions.sec, RealFunctions.csc, hq1, hq2] at hw ⊢ <;>
    first | tauto | (refine ⟨by tauto, by tauto, fun _ => ?_⟩; simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hch]; tauto) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, Defined, eval, FieldInterpretation.real, i2, im1, i3, hk_m, hk_n, n1, n2, n3, n4, n5, hk_p, p3, p4, p5, RealFunctions.sec, RealFunctions.csc, hq1, hq2] at ht hΦ1 hΦ2 ⊢
    refine HasDerivAt.congr_deriv (by
      first
        | exact (hΦ1.const_mul _).add ((hΦ2.const_mul _).neg)
        | exact ((hΦ1.const_mul _).neg).add (hΦ2.const_mul _)
        | exact (hΦ1.neg).add hΦ2
        | exact hΦ1.add (hΦ2.neg)
        | exact hΦ1.add hΦ2
        | exact (hΦ1.const_mul _).add (hΦ2.const_mul _)) ?_
    have hrel := Real.sin_sq_add_cos_sq (env "a" + env "b" * t)
    have hB : Real.sin (env "a" + env "b" * t) ≠ 0 := by first | assumption | tauto | (trace_state; sorry)
    rw [show Real.cot (env "a" + env "b" * t) ^ kp = Real.cot (env "a" + env "b" * t) ^ (kp - 2) * Real.cot (env "a" + env "b" * t) ^ (2 : ℤ) by
      rw [← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring]
    generalize Real.cot (env "a" + env "b" * t) ^ (kp - 2) = Q
    simp only [zpow_add₀ hB, zpow_sub₀ hB, zpow_neg, zpow_ofNat, zpow_one] at ⊢
    simp only [Real.cot_eq_cos_div_sin] at ⊢
    try generalize Real.sin (env "a" + env "b" * t) ^ kn = P
    generalize (env "c" + env "d" * t) ^ km = M
    generalize Real.sin (env "a" + env "b" * t) = S at *
    generalize Real.cos (env "a" + env "b" * t) = C at *
    field_simp
    linear_combination (-M*Q/P) * hrel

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

/-- **4.7.6 #1** with `b (n + 1) ≠ 0` and `m > 0`.** -/
theorem rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.conditions rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.body rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.result rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * (env "n" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_m := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hk : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_m
    rw [h_m] at hg_m
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.body → (j < 0 → I.sin (env "a" + env "b" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
    tauto
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2]
    first | exact ⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, e2, Toolkit.toInt_neg_one]
    first | exact ⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, hW'⟩ | (trace_state; sorry)
  · simp only [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (k - 1) * I.sin (env "a" + env "b" * t) ^ (j + 1)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2]
    have hEF : eval I (Function.update env "x" t) rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.body = (env "c" + env "d" * t) ^ k * I.cos (env "a" + env "b" * t) * I.sin (env "a" + env "b" * t) ^ j := by
      simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate, eval, hk_m, hk_n]
      try ring
    set u := (env "b" * (env "n" + 1))⁻¹ with hu_def
    have hU : (env "b" * (env "n" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.result) =
        fun w => 1 * (env "c" + env "d" * w) ^ k * I.sin (env "a" + env "b" * w) ^ (j + 1) * u + -1 * env "d" * env "m" * u * Φ "I1" w := by
      funext w
      simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, e2, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hG1 : I.sin (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hG0 : I.sin (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hlinE : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d") t := by
      have := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hlinA : HasDerivAt (fun w => (env "a" + env "b" * w)) (env "b") t := by
      have := ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hGd : HasDerivAt (fun w => I.sin (env "a" + env "b" * w)) (I.cos (env "a" + env "b" * t) * env "b") t := by
      have := HasDerivAt.comp t (hs _) hlinA
      convert this using 1 <;> first | rfl | ring1 | (funext w; rfl)
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hlinE).const_mul (1)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hG1) hGd)).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hP : (env "c" + env "d" * t) ^ k = (env "c" + env "d" * t) ^ (k - 1) * (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hP, Toolkit.zpow_add_one_of _ _ hG0]
    generalize (env "c" + env "d" * t) ^ (k - 1) = P
    generalize I.sin (env "a" + env "b" * t) ^ j = Y
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (P * Y * (env "c" + env "d" * t) * I.cos (env "a" + env "b" * t)) * hU

theorem rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.Holds .real :=
  rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.Holds .complex :=
  rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.7.6 #2** with `b (n + 1) ≠ 0` and `m > 0`.** -/
theorem rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.conditions rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.body rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.result rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * (env "n" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_m := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hk : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_m
    rw [h_m] at hg_m
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.body → (j < 0 → I.cos (env "a" + env "b" * w) ≠ 0) := by
    intro w h
    simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate, Defined, eval, hk_m, hk_n] at h
    tauto
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2]
    first | exact ⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, e2, Toolkit.toInt_neg_one]
    first | exact ⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, hW'⟩ | (trace_state; sorry)
  · simp only [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (k - 1) * I.cos (env "a" + env "b" * t) ^ (j + 1)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2]
    have hEF : eval I (Function.update env "x" t) rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.body = (env "c" + env "d" * t) ^ k * I.sin (env "a" + env "b" * t) * I.cos (env "a" + env "b" * t) ^ j := by
      simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate, eval, hk_m, hk_n]
      try ring
    set u := (env "b" * (env "n" + 1))⁻¹ with hu_def
    have hU : (env "b" * (env "n" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.result) =
        fun w => (-1) * (env "c" + env "d" * w) ^ k * I.cos (env "a" + env "b" * w) ^ (j + 1) * u + env "d" * env "m" * u * Φ "I1" w := by
      funext w
      simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, e2, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hG1 : I.cos (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hG0 : I.cos (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hlinE : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d") t := by
      have := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hlinA : HasDerivAt (fun w => (env "a" + env "b" * w)) (env "b") t := by
      have := ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hGd : HasDerivAt (fun w => I.cos (env "a" + env "b" * w)) (-I.sin (env "a" + env "b" * t) * env "b") t := by
      have := HasDerivAt.comp t (hcs _) hlinA
      convert this using 1 <;> first | rfl | ring1 | (funext w; rfl)
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hlinE).const_mul ((-1))).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hG1) hGd)).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hP : (env "c" + env "d" * t) ^ k = (env "c" + env "d" * t) ^ (k - 1) * (env "c" + env "d" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hP, Toolkit.zpow_add_one_of _ _ hG0]
    generalize (env "c" + env "d" * t) ^ (k - 1) = P
    generalize I.cos (env "a" + env "b" * t) ^ j = Y
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (P * Y * (env "c" + env "d" * t) * I.sin (env "a" + env "b" * t)) * hU

theorem rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.Holds .real :=
  rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_complex_integer_exponents : rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.Holds .complex :=
  rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.7.6 #16** with `b d (n + 1) ≠ 0` and `m > 0`.** -/
theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.conditions rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.body rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.result rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "d" * (env "n" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_m := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hk : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_m
    rw [h_m] at hg_m
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.body → (j < 0 → (env "a" + env "b" * I.sin (env "c" + env "d" * w)) ≠ 0) := by
    intro w h
    simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
    tauto
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2]
    first | exact ⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, e2, Toolkit.toInt_neg_one]
    first | exact ⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, hW'⟩ | (trace_state; sorry)
  · simp only [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (k - 1) * (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ^ (j + 1)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2]
    have hEF : eval I (Function.update env "x" t) rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.body = (env "e" + env "f" * t) ^ k * I.cos (env "c" + env "d" * t) * (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ^ j := by
      simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, eval, hk_m, hk_n]
      try ring
    set u := (env "b" * env "d" * (env "n" + 1))⁻¹ with hu_def
    have hU : (env "b" * env "d" * (env "n" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.result) =
        fun w => 1 * (env "e" + env "f" * w) ^ k * (env "a" + env "b" * I.sin (env "c" + env "d" * w)) ^ (j + 1) * u + -1 * env "f" * env "m" * u * Φ "I1" w := by
      funext w
      simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, e2, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hG1 : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hG0 : (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hlinE : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
      have := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hlinA : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d") t := by
      have := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hGd : HasDerivAt (fun w => (env "a" + env "b" * I.sin (env "c" + env "d" * w))) (env "b" * (I.cos (env "c" + env "d" * t) * env "d")) t := by
      have := (HasDerivAt.comp t (hs _) hlinA).const_mul (env "b") |>.const_add (env "a")
      convert this using 1 <;> first | rfl | ring1 | (funext w; rfl)
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hlinE).const_mul (1)).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hG1) hGd)).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hP : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 1) * (env "e" + env "f" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hP, Toolkit.zpow_add_one_of _ _ hG0]
    generalize (env "e" + env "f" * t) ^ (k - 1) = P
    generalize (env "a" + env "b" * I.sin (env "c" + env "d" * t)) ^ j = Y
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (P * Y * (env "e" + env "f" * t) * I.cos (env "c" + env "d" * t)) * hU

theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.Holds .real :=
  rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.Holds .complex :=
  rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.7.6 #17** with `b d (n + 1) ≠ 0` and `m > 0`.** -/
theorem rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.conditions rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.body rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.result rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW : (env "b" * env "d" * (env "n" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg_m := hc (.gt (.var "m") (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate, Defined, eval, hk_m, hk_n] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hk : 0 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg_m
    rw [h_m] at hg_m
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((k : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg_m
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "m" + -1 * 1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e1' : I.toInt? (env "m" + -1) = some (k - 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : I.toInt? (env "n" + 1) = some (j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.body → (j < 0 → (env "a" + env "b" * I.cos (env "c" + env "d" * w)) ≠ 0) := by
    intro w h
    simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate, Defined, eval, hk_m, hk_n] at h
    tauto
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, e1, e1', e2]
    first | exact ⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, e2, Toolkit.toInt_neg_one]
    first | exact ⟨⟨fun h' => absurd h' (by omega), fun h' => h (by omega)⟩, hW'⟩ | (trace_state; sorry)
  · simp only [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" + env "f" * t) ^ (k - 1) * (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ^ (j + 1)) t := by
      convert hΦ using 1
      simp [eval, e1, e1', e2]
    have hEF : eval I (Function.update env "x" t) rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.body = (env "e" + env "f" * t) ^ k * I.sin (env "c" + env "d" * t) * (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ^ j := by
      simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate, eval, hk_m, hk_n]
      try ring
    set u := (env "b" * env "d" * (env "n" + 1))⁻¹ with hu_def
    have hU : (env "b" * env "d" * (env "n" + 1)) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.result) =
        fun w => (-1) * (env "e" + env "f" * w) ^ k * (env "a" + env "b" * I.cos (env "c" + env "d" * w)) ^ (j + 1) * u + env "f" * env "m" * u * Φ "I1" w := by
      funext w
      simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, e2, Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hG1 : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hG0 : (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    have hlinE : HasDerivAt (fun w => (env "e" + env "f" * w)) (env "f") t := by
      have := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hlinA : HasDerivAt (fun w => (env "c" + env "d" * w)) (env "d") t := by
      have := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
      convert this using 1 <;> first | ring | (funext w; simp only [id])
    have hGd : HasDerivAt (fun w => (env "a" + env "b" * I.cos (env "c" + env "d" * w))) (env "b" * (-I.sin (env "c" + env "d" * t) * env "d")) t := by
      have := (HasDerivAt.comp t (hcs _) hlinA).const_mul (env "b") |>.const_add (env "a")
      convert this using 1 <;> first | rfl | ring1 | (funext w; rfl)
    refine (((((HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr (by omega))) hlinE).const_mul ((-1))).mul
      (HasDerivAt.comp t (hasDerivAt_zpow (j + 1) _ hG1) hGd)).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hP : (env "e" + env "f" * t) ^ k = (env "e" + env "f" * t) ^ (k - 1) * (env "e" + env "f" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hP, Toolkit.zpow_add_one_of _ _ hG0]
    generalize (env "e" + env "f" * t) ^ (k - 1) = P
    generalize (env "a" + env "b" * I.cos (env "c" + env "d" * t)) ^ j = Y
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (P * Y * (env "e" + env "f" * t) * I.sin (env "c" + env "d" * t)) * hU

theorem rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.Holds .real :=
  rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_complex_integer_exponents : rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.Holds .complex :=
  rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.7.6 #14: `csc θ sec θ = 2 csc (2 θ)`. -/
theorem rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting_holds_real : rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.conditions
    rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.body rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.result
      rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi04_07_06Rule016LinearPowerTimesCscPowerTimesSecPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [Toolkit.real_pow_defined_iff] at *
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  obtain ⟨⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (FieldInterpretation.real.toInt?_eq _ _).1 hk
  have hz : ∀ u : ℝ, PowerExtension.real.pow u (k : ℝ) = u ^ k := fun u => Real.rpow_intCast u k
  have hs : ∀ x : ℝ, Real.sin (2 * a + 2 * b * x) =
      2 * Real.sin (a + b * x) * Real.cos (a + b * x) := by
    intro x
    rw [← Real.sin_two_mul]
    ring_nf
  have hn : ∀ᶠ x in 𝓝 t, Real.sin (2 * a + 2 * b * x) ≠ 0 := by
    filter_upwards [h2, h4] with x h h'
    rw [hs]
    exact mul_ne_zero (mul_ne_zero two_ne_zero h) h'
  refine ⟨⟨h1, hn, hn.mono fun x h => Or.inr ⟨one_div_ne_zero h, k, rfl⟩⟩,
    fun Φ i => ⟨Or.inl two_pos, (i.const_mul _).congr_deriv ?_⟩⟩
  have s0 : Real.sin (a + b * t) ≠ 0 := h2.self_of_nhds
  have c0 : Real.cos (a + b * t) ≠ 0 := h4.self_of_nhds
  change _ * (_ * PowerExtension.real.pow (1 / Real.sin (2 * a + 2 * b * t)) (k : ℝ)) =
    _ * PowerExtension.real.pow (1 / Real.sin (a + b * t)) (k : ℝ) *
      PowerExtension.real.pow (1 / Real.cos (a + b * t)) (k : ℝ)
  have he : (1 / Real.sin (a + b * t)) ^ k * (1 / Real.cos (a + b * t)) ^ k =
      2 ^ k * (1 / Real.sin (2 * a + 2 * b * t)) ^ k := by
    rw [← mul_zpow, ← mul_zpow, hs]
    congr 1
    field_simp
  rw [hz, hz, hz, hz]
  linear_combination (-PowerExtension.real.pow (c + d * t) m) * he

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.7.6 #1: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.conditions
      rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.body rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.result
      rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * t)) (n + 1) = P.pow (I.sin (a + b * t)) n * (I.sin (a + b * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.sin (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (I.sin (a + b * t)) n = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_real : rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_complex : rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #2: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.conditions
      rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.body rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.result
      rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.cos (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * t)) (n + 1) = P.pow (I.cos (a + b * t)) n * (I.cos (a + b * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.cos (a + b * t)) (n + 1) = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (I.cos (a + b * t)) n = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_real : rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_complex : rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #16: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.conditions
      rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.body rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.result
      rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (c + d * t)) (n + 1) = P.pow (a + b * I.sin (c + d * t)) n *
    (a + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.sin (c + d * t)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_real : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_complex : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #17: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.conditions
      rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.body rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.result
      rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.cos (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.cos (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.cos (c + d * t)) (n + 1) = P.pow (a + b * I.cos (c + d * t)) n *
    (a + b * I.cos (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.cos (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.cos (c + d * t)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * cs1 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_real : rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_complex : rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

/-- 4.7.6 #10: splitting into two integrals. -/
theorem rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion.conditions
      rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion.body rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion.result
      rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.tan (a + b * t)) (p + (-2)) = P.pow (I.tan (a + b * t)) p /
    (I.tan (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) p = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion_holds_real : rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion.HoldsForAllExponents .real :=
  rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion_holds_complex : rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion.HoldsForAllExponents .complex :=
  rubi04_07_06Rule010LinearPowerTimesSecTimesTanPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

/-- 4.7.6 #11: splitting into two integrals. -/
theorem rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion.conditions
      rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion.body rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion.result
      rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tan_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sec (a + b * t)) (n + 2) = P.pow (I.fn UnaryOperation.sec (a + b * t)) n *
    (I.fn UnaryOperation.sec (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.tan (a + b * t)) (p + (-2)) = P.pow (I.tan (a + b * t)) p /
    (I.tan (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.cos (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.cos (a + b * t))⁻¹) n = W4 at *
  generalize P.pow (c + d * t) m = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion_holds_real : rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion.HoldsForAllExponents .real :=
  rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion_holds_complex : rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion.HoldsForAllExponents .complex :=
  rubi04_07_06Rule011LinearPowerTimesSecPowerTimesTanPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

/-- 4.7.6 #12: splitting into two integrals. -/
theorem rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.conditions
      rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.body rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.result
      rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cot (a + b * x)) (p + (-2)) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cot (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.cot (a + b * t)) p /
    (I.fn UnaryOperation.cot (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb40 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb40)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hd1 h1 h2 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) p = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion_holds_real : rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.HoldsForAllExponents .real :=
  rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion_holds_complex : rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion.HoldsForAllExponents .complex :=
  rubi04_07_06Rule012LinearPowerTimesCscTimesCotPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

/-- 4.7.6 #13: splitting into two integrals. -/
theorem rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.conditions
      rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.body rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.result
      rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.cot_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cot (a + b * x)) (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csc (a + b * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.fun_neg).fun_add h2).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cot (a + b * t)) (p + (-2)) = P.pow (I.fn UnaryOperation.cot (a + b * t)) p /
    (I.fn UnaryOperation.cot (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn UnaryOperation.csc (a + b * t)) (n + 2) = P.pow (I.fn UnaryOperation.csc (a + b * t)) n *
    (I.fn UnaryOperation.csc (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 h2 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (p + (-2)) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) p = W2 at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) (n + 2) = W3 at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) n = W4 at *
  generalize P.pow (c + d * t) m = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion_holds_real : rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.HoldsForAllExponents .real :=
  rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion_holds_complex : rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion.HoldsForAllExponents .complex :=
  rubi04_07_06Rule013LinearPowerTimesCscPowerTimesCotPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #19: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.conditions
      rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.body rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.result
      rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.cot (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.cot (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.cot (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.cot (c + d * t)) n * (a + b * I.fn UnaryOperation.cot (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (cs1 * sn1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_real : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_complex : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #21: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate.body rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate.result
      rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := fc.csc_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (c + d * t)) n * (a + b * I.fn UnaryOperation.csc (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * sn1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #9: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate.conditions
      rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate.body rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate.result
      rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := fc.cot_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cot (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cot (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_fieldInterpretation_cot fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cot (a + b * t)) (n + 1) = P.pow (I.fn UnaryOperation.cot (a + b * t)) n *
    (I.fn UnaryOperation.cot (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.cos (a + b * t) * (I.sin (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_real : rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_complex : rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #18: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate.conditions
      rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate.body rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate.result
      rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.tan (c + d * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.tan (c + d * t)) (n + 1) = P.pow (a + b * I.tan (c + d * t)) n *
    (a + b * I.tan (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (a + b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (c + d * t) * (I.cos (c + d * t))⁻¹)) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz4 : a + b * (sn1 * cs1⁻¹) = z4 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz4
  grind

theorem rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_real : rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_complex : rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #20: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate.conditions
      rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate.body rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate.result
      rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨hi1, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := fc.sec_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.sec (c + d * x)) (n + 1) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.sec (c + d * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c + d * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.sec (c + d * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.sec (c + d * t)) n * (a + b * I.fn UnaryOperation.sec (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb50 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (m + (-1)) = P.pow (e + f * t) m / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (a + b * (I.cos (c + d * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (a + b * (I.cos (c + d * t))⁻¹) n = W2 at *
  generalize P.pow (e + f * t) (m + (-1)) = W3 at *
  generalize P.pow (e + f * t) m = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz5 : a + b * cs1⁻¹ = z5 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz5
  grind

theorem rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_real : rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_complex : rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #8: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate.conditions
      rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate.body rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate.result
      rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := fc.tan_ne _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (a + b * x)) (n + 1) :=
    hb4.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.tan (a + b * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (I.tan (a + b * t)) (n + 1) = P.pow (I.tan (a + b * t)) n * (I.tan (a + b * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb40 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hb4 hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow (I.sin (a + b * t) * (I.cos (a + b * t))⁻¹) n = W2 at *
  generalize P.pow (c + d * t) (m + (-1)) = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  have hsc4 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb4_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb40
  have hb4_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb40
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_real : rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_complex : rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #6: lowering `m` by 1. -/
theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.conditions
      rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.body rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.result
      rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.tan_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sec (a + b * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow ((I.cos (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_real : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_complex : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 4.7.6 #7: lowering `m` by 1. -/
theorem rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate.conditions
      rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate.body rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate.result
      rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2, hb3⟩, hb4, hb5⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  simp only [K.pow_one] at *
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := fc.cot_ne _ hb4.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csc (a + b * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb10 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb10)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 hd1 h1 hp1
  simp only [fc.cot_eq, fc.csc_eq] at *
  generalize P.pow ((I.sin (a + b * t))⁻¹) n = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) m = W3 at *
  have hsc3 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  have hb5_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb50
  have hb5_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb50
  field_simp
  subst hz1
  grind

theorem rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate_holds_real : rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real

theorem rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate_holds_complex : rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Integration by parts for `L ^ m * S ^ n * g`, where `g` is a multiple of the derivative of
`S`: rules 6 to 9 and 21 to 24 for integer exponents.  `K` is the constant factor of the result. -/
private theorem Section04_07_06.hasDerivAt_zpow_mul_zpow_parts {L S Φ : 𝕜 → 𝕜} {l s g K t : 𝕜} {m n : ℤ} (hL : HasDerivAt L l t)
    (hS : HasDerivAt S s t) (hm : 0 < m) (h0 : S t ≠ 0 ∨ 0 ≤ n) (hK : (n + 1) * s * K = g)
    (hΦ : HasDerivAt Φ (L t ^ (m + -1) * S t ^ (n + 1)) t) :
    HasDerivAt (fun x => L x ^ m * S x ^ (n + 1) * K + -(l * m * K * Φ x))
      (L t ^ m * S t ^ n * g) t := by
  have h1 := (hasDerivAt_zpow m (L t) (.inr hm.le)).comp t hL
  have h2 := (hasDerivAt_zpow (n + 1) (S t) (h0.imp_right (by omega))).comp t hS
  refine (((h1.mul h2).mul_const K).add (hΦ.const_mul _).neg).congr_deriv ?_
  simp only [Function.comp_apply, add_sub_cancel_right, Int.cast_add, Int.cast_one,
    ← sub_eq_add_neg, ← hK]
  ring

/-- The derivative of `u + v x`. -/
private theorem Section04_07_06.hasDerivAt_affine (u v t : 𝕜) : HasDerivAt (fun x => u + v * x) v t := by
  simpa using ((hasDerivAt_id' t).const_mul v).const_add u

/-- The condition `m > 0`, read in the integers. -/
private theorem Section04_07_06.int_pos_of_lt {I : FieldInterpretation 𝕜} (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {v : 𝕜}
    {m : ℤ} (hv : v = m) (h : I.lt 0 v) : 0 < m := by
  exact_mod_cast (hlt 0 m).1 (by simpa [hv] using h)

/-- 4.7.6 #6 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (fc : TrigAndExpLaws I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.conditions rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.body
      rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.result rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have hp : env "p" = 1 := by
    simpa [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate, Condition.Holds, Defined, eval] using hcs (.eq (.var "p") (.int 1))
      (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate])
  simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, assignmentWithIntegralValues, hm, hn, hp,
    Toolkit.toInt_sub_one hm] at hcs hF ⊢
  obtain ⟨hm0, hb, hn0⟩ := hcs
  have hm0 := Section04_07_06.int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hF
  have hcos := fc.sec_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, h3⟩, fun Φ hΦ => ⟨⟨⟨h1, h2, h3⟩, hb, hn0⟩, ?_⟩⟩
  have hS := (Toolkit.hasDerivAt_fieldInterpretation_sec fc hcos).comp t (Section04_07_06.hasDerivAt_affine (env "a") (env "b") t)
  have hs : I.fn .sec (env "a" + env "b" * t) ≠ 0 := by
    rw [fc.sec_eq]; exact inv_ne_zero hcos
  rw [em]
  rw [en] at hn0 ⊢
  have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (m + -1) *
      I.fn .sec (env "a" + env "b" * t) ^ (n - 1 + 1)) t := by simpa using hΦ
  have key := Section04_07_06.hasDerivAt_zpow_mul_zpow_parts (n := n - 1) (K := ((n : 𝕜)⁻¹ * (env "b")⁻¹))
    (Section04_07_06.hasDerivAt_affine (env "c") (env "d") t) hS hm0 (.inl hs) rfl hΦ'
  simp only [sub_add_cancel, Function.comp_apply] at key
  refine (key.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · rw [zpow_sub_one₀ hs]
    simp only [fc.tan_eq, fc.sec_eq]
    push_cast
    field_simp
    ring
  · ring

theorem rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate.Holds .real :=
  rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real TrigAndExpLaws.real FieldInterpretation.real_lt_ratCast_iff

/-- 4.7.6 #7 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (fc : TrigAndExpLaws I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate.conditions rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate.body
      rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate.result rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have hp : env "p" = 1 := by
    simpa [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate, Condition.Holds, Defined, eval] using hcs (.eq (.var "p") (.int 1))
      (by simp [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate])
  simp [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate, Condition.Holds, Defined, eval, assignmentWithIntegralValues, hm, hn, hp,
    Toolkit.toInt_sub_one hm] at hcs hF ⊢
  obtain ⟨hm0, hb, hn0⟩ := hcs
  have hm0 := Section04_07_06.int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hF
  have hsin := fc.csc_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, h3⟩, fun Φ hΦ => ⟨⟨⟨h1, h2, h3⟩, hb, hn0⟩, ?_⟩⟩
  have hS := (Toolkit.hasDerivAt_fieldInterpretation_csc fc hsin).comp t (Section04_07_06.hasDerivAt_affine (env "a") (env "b") t)
  have hs : I.fn .csc (env "a" + env "b" * t) ≠ 0 := by
    rw [fc.csc_eq]; exact inv_ne_zero hsin
  rw [em]
  rw [en] at hn0 ⊢
  have hΦ' : HasDerivAt (Φ "I1") ((env "c" + env "d" * t) ^ (m + -1) *
      I.fn .csc (env "a" + env "b" * t) ^ (n - 1 + 1)) t := by simpa using hΦ
  have key := Section04_07_06.hasDerivAt_zpow_mul_zpow_parts (n := n - 1) (K := (-((n : 𝕜)⁻¹ * (env "b")⁻¹)))
    (Section04_07_06.hasDerivAt_affine (env "c") (env "d") t) hS hm0 (.inl hs) rfl hΦ'
  simp only [sub_add_cancel, Function.comp_apply] at key
  refine (key.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun x => ?_)
  · rw [zpow_sub_one₀ hs]
    simp only [fc.cot_eq, fc.csc_eq]
    push_cast
    field_simp
    ring
  · ring

theorem rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate.Holds .real :=
  rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real TrigAndExpLaws.real FieldInterpretation.real_lt_ratCast_iff

/-- 4.7.6 #8 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (fc : TrigAndExpLaws I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate.conditions rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate.body
      rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate.result rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate, Condition.Holds, Defined, eval, assignmentWithIntegralValues, hm, hn,
    Toolkit.toInt_sub_one hm,
    Toolkit.toInt_add_one hn] at hcs hF ⊢
  obtain ⟨hm0, -, hb, hn1⟩ := hcs
  have hm0 := Section04_07_06.int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h4⟩, h2, h3⟩ := hF
  have hcos := fc.tan_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, fun h => h3 (by omega)⟩, fun Φ hΦ =>
    ⟨⟨⟨h1, h2, fun h => h3 (by omega)⟩, hb, hn1⟩, ?_⟩⟩
  have hS := (Toolkit.hasDerivAt_fieldInterpretation_tan fc hcos).comp t (Section04_07_06.hasDerivAt_affine (env "a") (env "b") t)
  have h0 : I.tan (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ n :=
    (lt_or_ge n 0).imp_left fun h => (h3 h).self_of_nhds
  rw [en] at hn1 ⊢
  rw [em]
  refine ((Section04_07_06.hasDerivAt_zpow_mul_zpow_parts (K := (((n : 𝕜) + 1)⁻¹ * (env "b")⁻¹))
    (Section04_07_06.hasDerivAt_affine (env "c") (env "d") t) hS hm0 h0 rfl hΦ).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
  · simp only [Function.comp_apply, fc.sec_eq]
    field_simp
  · simp only [Function.comp_apply]

theorem rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate.Holds .real :=
  rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real TrigAndExpLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate.Holds .complex :=
  rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex TrigAndExpLaws.complex FieldInterpretation.complex_lt_ratCast_iff

/-- 4.7.6 #9 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (fc : TrigAndExpLaws I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate.conditions rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate.body
      rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate.result rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate, Condition.Holds, Defined, eval, assignmentWithIntegralValues, hm, hn,
    Toolkit.toInt_sub_one hm,
    Toolkit.toInt_add_one hn] at hcs hF ⊢
  obtain ⟨hm0, -, hb, hn1⟩ := hcs
  have hm0 := Section04_07_06.int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h4⟩, h2, h3⟩ := hF
  have hsin := fc.cot_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, fun h => h3 (by omega)⟩, fun Φ hΦ =>
    ⟨⟨⟨h1, h2, fun h => h3 (by omega)⟩, hb, hn1⟩, ?_⟩⟩
  have hS := (Toolkit.hasDerivAt_fieldInterpretation_cot fc hsin).comp t (Section04_07_06.hasDerivAt_affine (env "a") (env "b") t)
  have h0 : I.fn .cot (env "a" + env "b" * t) ≠ 0 ∨ 0 ≤ n :=
    (lt_or_ge n 0).imp_left fun h => (h3 h).self_of_nhds
  rw [en] at hn1 ⊢
  rw [em]
  refine ((Section04_07_06.hasDerivAt_zpow_mul_zpow_parts (K := (-(((n : 𝕜) + 1)⁻¹ * (env "b")⁻¹)))
    (Section04_07_06.hasDerivAt_affine (env "c") (env "d") t) hS hm0 h0 rfl hΦ).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
  · simp only [Function.comp_apply, fc.csc_eq]
    field_simp
  · simp only [Function.comp_apply]
    ring

theorem rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate.Holds .real :=
  rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real TrigAndExpLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_complex_integer_exponents : rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate.Holds .complex :=
  rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex TrigAndExpLaws.complex FieldInterpretation.complex_lt_ratCast_iff

/-- 4.7.6 #18 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (fc : TrigAndExpLaws I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate.conditions rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate.body
      rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate.result rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate, Condition.Holds, Defined, eval, assignmentWithIntegralValues, hm, hn,
    Toolkit.toInt_sub_one hm,
    Toolkit.toInt_add_one hn] at hcs hF ⊢
  obtain ⟨hm0, -, ⟨hb, hd⟩, hn1⟩ := hcs
  have hm0 := Section04_07_06.int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h4⟩, h2, h3⟩ := hF
  have hcos := fc.tan_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, fun h => h3 (by omega)⟩, fun Φ hΦ =>
    ⟨⟨⟨h1, h2, fun h => h3 (by omega)⟩, ⟨hb, hd⟩, hn1⟩, ?_⟩⟩
  have hS := ((Toolkit.hasDerivAt_fieldInterpretation_tan fc hcos).comp t (Section04_07_06.hasDerivAt_affine (env "c") (env "d") t)).const_mul
    (env "b") |>.const_add (env "a")
  have h0 : env "a" + env "b" * I.tan (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ n :=
    (lt_or_ge n 0).imp_left fun h => (h3 h).self_of_nhds
  rw [en] at hn1 ⊢
  rw [em]
  refine ((Section04_07_06.hasDerivAt_zpow_mul_zpow_parts (K := (((n : 𝕜) + 1)⁻¹ * ((env "d")⁻¹ * (env "b")⁻¹)))
    (Section04_07_06.hasDerivAt_affine (env "e") (env "f") t) hS hm0 h0 rfl hΦ).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
  · simp only [Function.comp_apply, fc.sec_eq]
    field_simp
  · simp only [Function.comp_apply]

theorem rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate.Holds .real :=
  rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real TrigAndExpLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate.Holds .complex :=
  rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex TrigAndExpLaws.complex FieldInterpretation.complex_lt_ratCast_iff

/-- 4.7.6 #19 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (fc : TrigAndExpLaws I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.conditions rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.body
      rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.result rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate, Condition.Holds, Defined, eval, assignmentWithIntegralValues, hm, hn,
    Toolkit.toInt_sub_one hm,
    Toolkit.toInt_add_one hn] at hcs hF ⊢
  obtain ⟨hm0, -, ⟨hb, hd⟩, hn1⟩ := hcs
  have hm0 := Section04_07_06.int_pos_of_lt hlt em hm0
  obtain ⟨⟨h1, h4⟩, h2, h3⟩ := hF
  have hsin := fc.cot_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, fun h => h3 (by omega)⟩, fun Φ hΦ =>
    ⟨⟨⟨h1, h2, fun h => h3 (by omega)⟩, ⟨hb, hd⟩, hn1⟩, ?_⟩⟩
  have hS := ((Toolkit.hasDerivAt_fieldInterpretation_cot fc hsin).comp t (Section04_07_06.hasDerivAt_affine (env "c") (env "d") t)).const_mul
    (env "b") |>.const_add (env "a")
  have h0 : env "a" + env "b" * I.fn .cot (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ n :=
    (lt_or_ge n 0).imp_left fun h => (h3 h).self_of_nhds
  rw [en] at hn1 ⊢
  rw [em]
  refine ((Section04_07_06.hasDerivAt_zpow_mul_zpow_parts (K := (-(((n : 𝕜) + 1)⁻¹ * ((env "d")⁻¹ * (env "b")⁻¹))))
    (Section04_07_06.hasDerivAt_affine (env "e") (env "f") t) hS hm0 h0 rfl hΦ).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
  · simp only [Function.comp_apply, fc.csc_eq]
    field_simp
  · simp only [Function.comp_apply]
    ring

theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.Holds .real :=
  rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real TrigAndExpLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_complex_integer_exponents : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate.Holds .complex :=
  rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex TrigAndExpLaws.complex FieldInterpretation.complex_lt_ratCast_iff

/-- 4.7.6 #20 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (fc : TrigAndExpLaws I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate.conditions rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate.body
      rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate.result rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate, Condition.Holds, Defined, eval, assignmentWithIntegralValues, hm, hn,
    Toolkit.toInt_sub_one hm,
    Toolkit.toInt_add_one hn] at hcs hF ⊢
  obtain ⟨hm0, -, ⟨hb, hd⟩, hn1⟩ := hcs
  have hm0 := Section04_07_06.int_pos_of_lt hlt em hm0
  obtain ⟨⟨⟨h1, h4⟩, h5⟩, h2, h3⟩ := hF
  have hcos := fc.sec_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, fun h => h3 (by omega)⟩, fun Φ hΦ =>
    ⟨⟨⟨h1, h2, fun h => h3 (by omega)⟩, ⟨hb, hd⟩, hn1⟩, ?_⟩⟩
  have hS := ((Toolkit.hasDerivAt_fieldInterpretation_sec fc hcos).comp t (Section04_07_06.hasDerivAt_affine (env "c") (env "d") t)).const_mul
    (env "b") |>.const_add (env "a")
  have h0 : env "a" + env "b" * I.fn .sec (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ n :=
    (lt_or_ge n 0).imp_left fun h => (h3 h).self_of_nhds
  rw [en] at hn1 ⊢
  rw [em]
  refine ((Section04_07_06.hasDerivAt_zpow_mul_zpow_parts (K := (((n : 𝕜) + 1)⁻¹ * ((env "d")⁻¹ * (env "b")⁻¹)))
    (Section04_07_06.hasDerivAt_affine (env "e") (env "f") t) hS hm0 h0 rfl hΦ).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
  · simp only [Function.comp_apply, fc.sec_eq, fc.tan_eq]
    field_simp
  · simp only [Function.comp_apply]

theorem rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate.Holds .real :=
  rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real TrigAndExpLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate.Holds .complex :=
  rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex TrigAndExpLaws.complex FieldInterpretation.complex_lt_ratCast_iff

/-- 4.7.6 #21 for integer exponents, in any interpretation with the usual derivatives. -/
theorem rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (fc : TrigAndExpLaws I)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate.conditions rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate.body
      rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate.result rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  rcases hm : I.toInt? (env "m") with _ | m
  · simpa [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate, Defined, eval, hm] using hF.self_of_nhds
  rcases hn : I.toInt? (env "n") with _ | n
  · simpa [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate, Defined, eval, hn] using hF.self_of_nhds
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate, Condition.Holds, Defined, eval, assignmentWithIntegralValues, hm, hn,
    Toolkit.toInt_sub_one hm,
    Toolkit.toInt_add_one hn] at hcs hF ⊢
  obtain ⟨hm0, -, ⟨hb, hd⟩, hn1⟩ := hcs
  have hm0 := Section04_07_06.int_pos_of_lt hlt em hm0
  obtain ⟨⟨⟨h1, h4⟩, h5⟩, h2, h3⟩ := hF
  have hsin := fc.csc_ne _ h2.self_of_nhds
  refine ⟨⟨fun h => absurd h (by omega), h2, fun h => h3 (by omega)⟩, fun Φ hΦ =>
    ⟨⟨⟨h1, h2, fun h => h3 (by omega)⟩, ⟨hb, hd⟩, hn1⟩, ?_⟩⟩
  have hS := ((Toolkit.hasDerivAt_fieldInterpretation_csc fc hsin).comp t (Section04_07_06.hasDerivAt_affine (env "c") (env "d") t)).const_mul
    (env "b") |>.const_add (env "a")
  have h0 : env "a" + env "b" * I.fn .csc (env "c" + env "d" * t) ≠ 0 ∨ 0 ≤ n :=
    (lt_or_ge n 0).imp_left fun h => (h3 h).self_of_nhds
  rw [en] at hn1 ⊢
  rw [em]
  refine ((Section04_07_06.hasDerivAt_zpow_mul_zpow_parts (K := (-(((n : 𝕜) + 1)⁻¹ * ((env "d")⁻¹ * (env "b")⁻¹))))
    (Section04_07_06.hasDerivAt_affine (env "e") (env "f") t) hS hm0 h0 rfl hΦ).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
  · simp only [Function.comp_apply, fc.csc_eq, fc.cot_eq]
    field_simp
  · simp only [Function.comp_apply]
    ring

theorem rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate.Holds .real :=
  rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real TrigAndExpLaws.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_complex_integer_exponents : rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate.Holds .complex :=
  rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex TrigAndExpLaws.complex FieldInterpretation.complex_lt_ratCast_iff

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion.conditions rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion.body rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion.result rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp3 := L.shift (v := I.tan (a + b * x)) (e := p + -1 * 2) (r := P.pow (I.tan (a + b * x)) p * (I.tan (a + b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.sin (a + b * x)) (e := n + -1 * 2) (r := P.pow (I.sin (a + b * x)) n * (I.sin (a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H4, H5⟩, H6, hp3.1⟩, ⟨H4, hp4.1⟩, H6, H7⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * x) m * P.pow (I.sin (a + b * x)) n * P.pow (I.tan (a + b * x)) p * (I.sin (a + b * x) - 1) * (I.sin (a + b * x) + 1) * (I.cos (a + b * x) * I.tan (a + b * x) + I.sin (a + b * x)))) / (I.cos (a + b * x) * I.sin (a + b * x) ^ 2 * I.tan (a + b * x) ^ 2)) (L.fn.tan_eq (a + b * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * x) m * P.pow (I.sin (a + b * x)) n * P.pow (I.tan (a + b * x)) p)) / (I.cos (a + b * x) ^ 2 * I.tan (a + b * x) ^ 2)) (L.fn.cos_sq_eq (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.fn.tan_ne _ H6)
  have hx2 : I.sin (a + b * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx3 : I.tan (a + b * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.sin (a + b * x) = X1 at *
  generalize I.tan (a + b * x) = X2 at *
  generalize P.pow (c + d * x) m = X3 at *
  generalize P.pow X1 n = X4 at *
  generalize P.pow X2 p = X5 at *
  field_simp
  ring

theorem rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion_holds_real : rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion.HoldsForAllExponents .real := rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion_holds_complex : rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion.HoldsForAllExponents .complex := rubi04_07_06Rule004LinearPowerTimesSinPowerTimesTanPowerExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion.conditions rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion.body rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion.result rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨H4, H5⟩, H6, H7⟩ := hF
  have hp3 := L.shift (v := I.fn .cot (a + b * x)) (e := p + -1 * 2) (r := P.pow (I.fn .cot (a + b * x)) p * (I.fn .cot (a + b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := I.cos (a + b * x)) (e := n + -1 * 2) (r := P.pow (I.cos (a + b * x)) n * (I.cos (a + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_neg, zpow_ofNat, pow_one])
  simp only [hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H4, H5⟩, H6, hp3.1⟩, ⟨H4, hp4.1⟩, H6, H7⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * x) m * P.pow (I.cos (a + b * x)) n * P.pow (I.fn .cot (a + b * x)) p * (I.cos (a + b * x) - 1) * (I.cos (a + b * x) + 1) * (I.cos (a + b * x) + I.fn .cot (a + b * x) * I.sin (a + b * x)))) / (I.sin (a + b * x) * I.cos (a + b * x) ^ 2 * I.fn .cot (a + b * x) ^ 2)) (L.fn.cot_eq (a + b * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * x) m * P.pow (I.cos (a + b * x)) n * P.pow (I.fn .cot (a + b * x)) p)) / (I.fn .cot (a + b * x) ^ 2 * I.sin (a + b * x) ^ 2)) (L.fn.cos_sq_eq (a + b * x)) ?_
  have hx1 : I.cos (a + b * x) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : I.fn .cot (a + b * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx3 : I.sin (a + b * x) ≠ 0 := (L.fn.cot_ne _ H6)
  generalize I.cos (a + b * x) = X1 at *
  generalize I.fn .cot (a + b * x) = X2 at *
  generalize P.pow (c + d * x) m = X3 at *
  generalize P.pow X1 n = X4 at *
  generalize P.pow X2 p = X5 at *
  field_simp
  ring

theorem rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion_holds_real : rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion.HoldsForAllExponents .real := rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion_holds_complex : rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion.HoldsForAllExponents .complex := rubi04_07_06Rule005LinearPowerTimesCosPowerTimesCotPowerExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy_holds_complex_integer_exponents : rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy, rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy_holds_complex : rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy, rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy_holds_real : rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy, rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy_holds_real_integer_exponents : rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy, rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule001LinearPowerTimesSinPowerTimesCosReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy_holds_complex_integer_exponents : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy, rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy_holds_complex : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy, rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy_holds_real : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy, rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy_holds_real_integer_exponents : rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy, rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule019LinearPowerTimesCosTimesPowerOfLinearInSinReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction_holds_complex_integer_exponents : rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction, rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction_holds_complex : rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction, rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction_holds_real : rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction, rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction_holds_real_integer_exponents : rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction, rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule020LinearPowerTimesSinTimesPowerOfLinearInCosReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy_holds_complex_integer_exponents : rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy, rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy_holds_complex : rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy, rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy_holds_real : rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy, rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy_holds_real_integer_exponents : rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy, rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule021LinearPowerTimesSecSquaredTimesPowerOfLinearInTanReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction_holds_complex_integer_exponents : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction, rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction_holds_complex : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction, rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction_holds_real : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction, rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction_holds_real_integer_exponents : rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction, rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule022LinearPowerTimesCscSquaredTimesPowerOfLinearInCotReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction_holds_complex_integer_exponents : rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction, rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction_holds_complex : rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction, rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction_holds_real : rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction, rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction_holds_real_integer_exponents : rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction, rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule002LinearPowerTimesSinTimesCosPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy_holds_complex_integer_exponents : rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy, rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy_holds_complex : rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy, rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy_holds_real : rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy, rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy_holds_real_integer_exponents : rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy, rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule023LinearPowerTimesSecTimesTanTimesPowerOfLinearInSecReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction_holds_complex_integer_exponents : rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction, rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction_holds_complex : rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction, rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction_holds_real : rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction, rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction, rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule024LinearPowerTimesCscTimesCotTimesPowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy_holds_complex : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy, rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy_holds_real : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy, rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy_holds_real_integer_exponents : rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy, rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule006LinearPowerTimesSecPowerTimesTanReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction_holds_complex : rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction, rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction_holds_real : rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction, rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction_holds_real_integer_exponents : rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.var "n")) (.int 0))]
    (by simp [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction, rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction])
      have h1 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule007LinearPowerTimesCscPowerTimesCotReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy_holds_complex_integer_exponents : rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy, rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy_holds_complex : rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy, rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy_holds_real : rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy, rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy_holds_real_integer_exponents : rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy, rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule008LinearPowerTimesSecSquaredTimesTanPowerReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction_holds_complex_integer_exponents : rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction, rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction_holds_complex : rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction, rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction_holds_real : rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction, rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction_holds_real_integer_exponents : rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction, rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "n") (.int (-1))) (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction])
      have h2 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_07_06Rule009LinearPowerTimesCscSquaredTimesCotPowerReductionNondegenerate_holds_real_integer_exponents
