module

public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules003To109AndUnreleasedRules090To091AndVersion4_16Rules007To066
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.TrinomialProducts
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

/-- integration.rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "p", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m")),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)]
  priority := 18327
  description := "RUBI 1.2.2.4 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:31" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#31"

/-- integration.rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:32"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "f")) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "c", "d", "e", "f", "p", "m"]
  conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m")),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)]
  priority := 18314
  description := "RUBI 1.2.2.4 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:32" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#32"

/-- integration.rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "p", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m")),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18346
  description := "RUBI 1.2.2.4 #33"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:33" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#33"

/-- integration.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "c", "d", "e", "f", "p", "m"]
  conditions := [.gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m")),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18304
  description := "RUBI 1.2.2.4 #34"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:34" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#34"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.conditions rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.body
    rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.result rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, ivl3, ivl4,
        ivl5] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate])
  have hn4_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkk, emm2, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        ivl4] at h hn0 hn4_0 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m + 2) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) *
        ((((env "a" * env "e") * (env "m" + 1)) +
        ((((-1) * env "b") * env "d") * ((env "m" + (2 * env "p")) + 3))) +
        (((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 5)) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkk, emm2, Toolkit.intValue_real_two, ivl4, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.result) =
            fun w => (((env "d" * ((env "f" * w)) ^ (m + 1)) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            (((env "a" * env "f") * (env "m" + 1)))⁻¹) +
            (1 * (((env "a" * (env "f") ^ 2) * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t ((((env "a" * env "f") * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn4_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.conditions rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.body
    rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.result rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, ivl3, ivl4,
        ivl5] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate])
  have hn4_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval,
      h0] at hc4
  have hn4_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval,
      h0] at hc4
  have hn4_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval,
      h0] at hc4
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkk, emm2, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
        ivl4] at h hn0 hn4_0 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m + 2) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) *
        ((((env "a" * env "e") * (env "m" + 1)) +
        ((((-1) * env "b") * env "d") * ((env "m" + (2 * env "p")) + 3))) +
        (((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 5)) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkk, emm2, Toolkit.intValue_complex_two, ivl4, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.result) =
            fun w => (((env "d" * ((env "f" * w)) ^ (m + 1)) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            (((env "a" * env "f") * (env "m" + 1)))⁻¹) +
            (1 * (((env "a" * (env "f") ^ 2) * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t ((((env "a" * env "f") * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn4_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.conditions rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.body
    rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.result rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkk, emm2, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        ivl4] at h hn3_0 hn3_1 hn3_2 ⊢
    try tauto
  · simp only [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m + 2) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + 1)) +
        (((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 5)) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkk, emm2, Toolkit.intValue_real_two, ivl4, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.result) =
            fun w => (((env "d" * ((env "f" * w)) ^ (m + 1)) *
            ((env "a" + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            (((env "a" * env "f") * (env "m" + 1)))⁻¹) +
            (1 * (((env "a" * (env "f") ^ 2) * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t ((((env "a" * env "f") * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb0 (by omega)
      · subst hm0
        exact absurd hb0 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 4))) ^ k =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.conditions rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.body
    rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.result rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate])
  have hn3_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h
  have hb0 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkk, emm2, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
        ivl4] at h hn3_0 hn3_1 hn3_2 ⊢
    try tauto
  · simp only [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m + 2) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + 1)) +
        (((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 5)) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkk, emm2, Toolkit.intValue_complex_two, ivl4, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.result) =
            fun w => (((env "d" * ((env "f" * w)) ^ (m + 1)) *
            ((env "a" + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            (((env "a" * env "f") * (env "m" + 1)))⁻¹) +
            (1 * (((env "a" * (env "f") ^ 2) * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "d")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t ((((env "a" * env "f") * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn3_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn3_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb0 (by omega)
      · subst hm0
        exact absurd hb0 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "f" * t)) ^ m = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 1) * ((env "f" * t)) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 4))) ^ k =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 1) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.conditions rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body
    rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.result rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
  have hn2 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
  have hn5_0 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    have h := hc5
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h
  have hb1 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkk, emmm2, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        ivl4] at h hn0 hn2 hn5_0 hn5_1 ⊢
    try tauto
  · simp only [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m - 2) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + (-1))) +
        ((((env "b" * env "e") * ((env "m" + (2 * env "p")) + 1)) +
        ((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 3))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkk, emmm2, Toolkit.intValue_real_two, ivl4, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.result) =
            fun w => ((((env "e" * env "f") * ((env "f" * w)) ^ (m - 1)) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) +
            (((-1) * (env "f") ^ 2) * ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "e" *
        env "f"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t (((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right,
        show m - 1 - 1 = m - 2 by ring]
    have hn2c : (((m : ℤ) : ℝ) + (4 * ((k : ℤ) : ℝ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn2
    have hn5_1c : (((m : ℤ) : ℝ) + (4 * ((k : ℤ) : ℝ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        have hdn0 : ((m : ℤ) : ℝ) + ((k : ℤ) : ℝ) * 4 + 3 ≠ 0 :=
            fun h0 => hn2c (by linear_combination (1) * h0)
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.conditions rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body
    rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.result rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
  have hn2 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
  have hn5_0 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    have h := hc5
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h
  have hb1 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkk, emmm2, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
        ivl4] at h hn0 hn2 hn5_0 hn5_1 ⊢
    try tauto
  · simp only [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m - 2) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + (-1))) +
        ((((env "b" * env "e") * ((env "m" + (2 * env "p")) + 1)) +
        ((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 3))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkk, emmm2, Toolkit.intValue_complex_two, ivl4, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.result) =
            fun w => ((((env "e" * env "f") * ((env "f" * w)) ^ (m - 1)) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) +
            (((-1) * (env "f") ^ 2) * ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "e" *
        env "f"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t (((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right,
        show m - 1 - 1 = m - 2 by ring]
    have hn2c : (((m : ℤ) : ℂ) + (4 * ((k : ℤ) : ℂ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn2
    have hn5_1c : (((m : ℤ) : ℂ) + (4 * ((k : ℤ) : ℂ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        have hdn0 : ((m : ℤ) : ℂ) + ((k : ℤ) : ℂ) * 4 + 3 ≠ 0 :=
            fun h0 => hn2c (by linear_combination (1) * h0)
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.conditions rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.body
    rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.result rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate])
  have hn4_0 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    have h := hc4
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate])
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkk, emmm2, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        ivl4] at h hn1 hn4_0 hn4_1 ⊢
    try tauto
  · simp only [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m - 2) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + (-1))) +
        (((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 3)) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkk, emmm2, Toolkit.intValue_real_two, ivl4, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.result) =
            fun w => ((((env "e" * env "f") * ((env "f" * w)) ^ (m - 1)) *
            ((env "a" + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) +
            (((-1) * (env "f") ^ 2) * ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emmm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "e" *
        env "f"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t (((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right,
        show m - 1 - 1 = m - 2 by ring]
    have hn1c : (((m : ℤ) : ℝ) + (4 * ((k : ℤ) : ℝ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn1
    have hn4_1c : (((m : ℤ) : ℝ) + (4 * ((k : ℤ) : ℝ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn4_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb0 (by omega)
      · subst hm0
        exact absurd hb0 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        have hdmk : (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 4))) ^ k =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        have hdn0 : ((m : ℤ) : ℝ) + ((k : ℤ) : ℝ) * 4 + 3 ≠ 0 :=
            fun h0 => hn1c (by linear_combination (1) * h0)
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.conditions rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.body
    rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.result rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, ivl3,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate])
  have hn4_0 : env "c" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_1 : (env "m" + (4 * env "p")) + 3 ≠ 0 := by
    have h := hc4
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h
  have hb0 : 1 < m := by
    have h := hc (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have hlem1 : m ≤ 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.body →
      (m < 0 → (env "f" * w) ≠ 0) ∧ (k < 0 → (env "a" + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkk, emmm2, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
        ivl4] at h hn1 hn4_0 hn4_1 ⊢
    try tauto
  · simp only [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "f" * t)) ^ (m - 2) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k)) *
        (((env "a" * env "e") * (env "m" + (-1))) +
        (((((-1) * env "c") * env "d") * ((env "m" + (4 * env "p")) + 3)) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkk, emmm2, Toolkit.intValue_complex_two, ivl4, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.result) =
            fun w => ((((env "e" * env "f") * ((env "f" * w)) ^ (m - 1)) *
            ((env "a" + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) +
            (((-1) * (env "f") ^ 2) * ((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emmm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.body =
        (((env "f" * t)) ^ (m) * (env "d" + (env "e" * (t) ^ 2))) *
        ((env "a" + (env "c" * (t) ^ 4))) ^ (k) := by
      simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "f" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t ((env "e" *
        env "f"))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m -
        1) _ (hdzm (m -
        1) (by omega))) ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t (((env "c" * ((env "m" + (4 * env "p")) + 3)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right,
        show m - 1 - 1 = m - 2 by ring]
    have hn1c : (((m : ℤ) : ℂ) + (4 * ((k : ℤ) : ℂ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn1
    have hn4_1c : (((m : ℤ) : ℂ) + (4 * ((k : ℤ) : ℂ))) + 3 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn4_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb0 (by omega)
      · subst hm0
        exact absurd hb0 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : (env "f" * t) ≠ 0 ∨ 0 ≤ m - 2 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have el1m : ((env "f" * t)) ^ (m - 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 1 hdmm
          rwa [show m - 2 + ((1 : ℕ) : ℤ) = m - 1 by push_cast; ring] at this
        have el2m : ((env "f" * t)) ^ (m) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 2 hdmm
          rwa [show m - 2 + ((2 : ℕ) : ℤ) = m by push_cast; ring] at this
        have el3m : ((env "f" * t)) ^ (m + 1) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 3 hdmm
          rwa [show m - 2 + ((3 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have el4m : ((env "f" * t)) ^ (m + 2) = ((env "f" * t)) ^ (m - 2) * ((env "f" * t)) ^ 4 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "f" * t)) (m - 2) 4 hdmm
          rwa [show m - 2 + ((4 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [el1m, el2m]
        have hdmk : (env "a" + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "a" + (env "c" * (t) ^ 4))) ^ k =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 1) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "a" + (env "c" * (t) ^ 4))) ^ (k + 2) =
            ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) * ((env "a" + (env "c" * (t) ^ 4))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "f" * t)) ^ (m - 2) = Pm
        generalize ((env "a" + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        have hdn0 : ((m : ℤ) : ℂ) + ((k : ℤ) : ℂ) * 4 + 3 ≠ 0 :=
            fun h0 => hn1c (by linear_combination (1) * h0)
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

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

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #27: lowering `m` by 2 and raising `p` by 1. -/
theorem rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.conditions
      rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.body rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.result
      rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hl2, hi1, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.2.2.4 #35: rewriting as the same integral. -/
theorem rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluated.conditions
      rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluated.body rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluated.result
      rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluated_holds_real : rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluated_holds_complex : rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #36: rewriting as the same integral. -/
theorem rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluated.conditions
      rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluated.body rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluated.result
      rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluated_holds_real : rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluated_holds_complex : rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #37: rewriting as another integral. -/
theorem rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting.conditions
      rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting.body rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting.result
      rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hi1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting_holds_real : rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting_holds_complex : rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule043XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.4 #38: rewriting as another integral. -/
theorem rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting.conditions
      rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting.body rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting.result
      rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc h1
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize P.pow (f * t) m = W2 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp

theorem rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting_holds_real : rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting_holds_complex : rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule044XPowerTimesQuadraticBinomialPowerOverQuarticBinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1224r30` with the condition `a ≠ 0`. -/
def rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction with
    id := rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m"))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #30: raising `p` by 1. -/
theorem rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.body
        rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.result
      rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hi1, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1224r28` with the conditions `a ≠ 0` and `c ≠ 0`. -/
def rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction with
    id := rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m"))] ++ [.ne (.var "a") (.int 0), .ne
      (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #28: lowering `m` by 2 and raising `p` by 1. -/
theorem rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.body
        rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.result
      rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hl2, hi1, -, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_mul
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize P.pow (f * t) (m + (-2)) = W3 at *
  generalize P.pow (a + c * t ^ 4) p = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1224r26` with the condition `c ≠ 0`. -/
def rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction with
    id := rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.var "m")) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m"))] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #26: lowering `p` by 1. -/
theorem rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.body
        rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.result
      rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, hn1, hn2, hi1, -, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : 4 * p + m + 1 = w1 at *
  generalize hw2 : m + 4 * p + 3 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1224r29` with the condition `a ≠ 0`. -/
def rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction with
    id := rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m"))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #29: raising `p` by 1. -/
theorem rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.body
        rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.result
      rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd1.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1224c45` with the condition `c ≠ 0`. -/
def rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "q"),
    .gt (.var "q") (.int 0),
    .gt (.var "m") (.int 3)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #45: splitting into two integrals. -/
theorem rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, ho1, ho2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1224c46` with the condition `c ≠ 0`. -/
def rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion with
    id := rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.nint (.var "q"),
    .gt (.var "m") (.int 3)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #46: splitting into two integrals. -/
theorem rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (f * t) (m + (-4)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1224c47` with the condition `c ≠ 0`. -/
def rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "q"),
    .gt (.var "q") (.int 0),
    .gt (.var "m") (.int 1),
    .ge (.int 3) (.var "m")] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #47: splitting into two integrals. -/
theorem rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, ho1, hl1, -, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1224c48` with the condition `c ≠ 0`. -/
def rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion with
    id := rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.nint (.var "q"),
    .gt (.var "q") (.int 0),
    .gt (.var "m") (.int 1),
    .ge (.int 3) (.var "m")] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #48: splitting into two integrals. -/
theorem rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, hl1, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1224c49` with the condition `a ≠ 0`. -/
def rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "q"),
    .gt (.var "q") (.int 0),
    .gt (.int 0) (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #49: splitting into two integrals. -/
theorem rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, ho1, ho2, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1224c50` with the condition `a ≠ 0`. -/
def rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion with
    id := rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.nint (.var "q"),
    .gt (.var "q") (.int 0),
    .gt (.int 0) (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #50: splitting into two integrals. -/
theorem rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1224c51` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "m") (.int 3)] ++ [.ne (.app2 .add (.app2 .add (.app2
      .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul
      (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))
      (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #51: splitting into two integrals. -/
theorem rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, hl1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1224c52` with the condition `c d^2 + a e^2 ≠ 0`. -/
def rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion with
    id := rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.nint (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "m") (.int 3)] ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #52: splitting into two integrals. -/
theorem rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, hl1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- 1.2.2.4 #85: factoring the quartic over `ℝ`. -/
theorem rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion_holds_real : rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion.conditions
    rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion.body rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion.result
      rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion.integrals
  intro env hcs t hF
  simp [rubi01_02_02_04Rule038XPowerTimesQuadraticBinomialOverQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, real_pow_defined_iff, Toolkit.real_lt_iff, Toolkit.real_root_two_eq, real_root_defined_two_iff] at *
  obtain ⟨h0, h1⟩ := hF
  obtain ⟨hE, he, hl⟩ := hcs
  have hQ : ∀ᶠ x in 𝓝 t, a + c * x ^ 4 ≠ 0 := h1.mono fun x h => Toolkit.base_ne_zero_of_neg_one_power id h
  have e0 : e ≠ 0 := Toolkit.base_ne_zero_of_neg_one_power id he
  have c0 : c ≠ 0 := by
    rintro rfl
    have h : a = 0 := by
      have : a * e ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero 2 e0)
    exact hQ.self_of_nhds (by rw [h]; ring)
  have hr : 0 ≤ 2 * c ^ 2 * d * e⁻¹ := by
    have h := mul_nonneg (mul_nonneg two_pos.le (sq_nonneg c)) hl.le
    linarith
  have q2 := Real.sq_sqrt hr
  generalize √(2 * c ^ 2 * d * e⁻¹) = q at *
  have hf : ∀ x : ℝ, c * (a + c * x ^ 4) = (c * d * e⁻¹ + -(q * x) + c * x ^ 2) *
    (c * d * e⁻¹ + q * x + c * x ^ 2) := by
    intro x
    have ha : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linarith
    rw [ha]
    linear_combination (x ^ 2) * q2
  have hAB : ∀ᶠ x in 𝓝 t, c * d * e⁻¹ + -(q * x) + c * x ^ 2 ≠ 0 ∧ c * d * e⁻¹ + q * x + c * x ^ 2
    ≠ 0 := by
    filter_upwards [hQ] with x h
    exact mul_ne_zero_iff.1 (by rw [← hf]; exact mul_ne_zero c0 h)
  refine ⟨⟨⟨h0, ⟨Or.inl e0, hr⟩, hAB.mono fun x h => Or.inl h.1⟩, h0, ⟨Or.inl e0, hr⟩,
    hAB.mono fun x h => Or.inl h.2⟩, fun Φ i1 i2 => ?_⟩
  refine ((i1.const_mul _).fun_add ((i2.const_mul _))).congr_deriv ?_
  obtain ⟨A0, B0⟩ := hAB.self_of_nhds
  have hi : (a + c * t ^ 4)⁻¹ = c * ((c * d * e⁻¹ + -(q * t) + c * t ^ 2) *
    (c * d * e⁻¹ + q * t + c * t ^ 2))⁻¹ := by
    rw [← hf]
    have := hQ.self_of_nhds
    field_simp
  rw [hi]
  have hk : d + e * t ^ 2 = e * ((c * d * e⁻¹ + -(q * t) + c * t ^ 2) +
    (c * d * e⁻¹ + q * t + c * t ^ 2)) / (2 * c) := by
    field_simp
    ring
  rw [hk]
  generalize c * d * e⁻¹ + -(q * t) + c * t ^ 2 = A at *
  generalize c * d * e⁻¹ + q * t + c * t ^ 2 = B at *
  generalize PowerExtension.real.pow (f * t) m = W at *
  field_simp
  ring

theorem rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.conditions rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.body rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.result rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have h1 : I.rootDefined (c * e⁻¹ * (2 * c * d + -1 * b * e)) 2 := by tauto
  have hc0 : c ≠ 0 := by tauto
  have he0 : e ≠ 0 := by tauto
  have hE : c * d ^ 2 + -1 * a * e ^ 2 = 0 := by tauto
  have hT : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by tauto
  have hx : P.powDefined (f * x) m := by tauto
  have hs1 := L.root_sq _ h1
  generalize I.root (c * e⁻¹ * (2 * c * d + -1 * b * e)) 2 = q at *
  obtain ⟨y, rfl⟩ : ∃ y, d = y * e := ⟨d * e⁻¹, by field_simp⟩
  have hs2 : q ^ 2 = c * (2 * c * y - b) := by rw [hs1]; field_simp; ring
  have hE2 : a = c * y ^ 2 := by
    have h2 : e ^ 2 * (a - c * y ^ 2) = 0 := by linear_combination -hE
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 he0))
  have hy : y * e * e⁻¹ = y := by field_simp
  have hy1 : c * (y * e) * e⁻¹ = c * y := by field_simp
  simp only [hy, hy1] at hF ⊢
  have hf : c * (a + b * x ^ 2 + c * x ^ 4) = (c * y + -1 * q * x + c * x ^ 2) * (c * y + q * x + c * x ^ 2) := by
    rw [hE2]
    linear_combination x ^ 2 * hs2
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero hc0 hT)
  have hv' : a + b * x ^ 2 + c * x ^ 4 = c⁻¹ * ((c * y + -1 * q * x + c * x ^ 2) * (c * y + q * x + c * x ^ 2)) := by rw [← hf]; field_simp
  have h2c := mul_ne_zero two_ne_zero hc0
  refine ⟨by tauto, ?_⟩
  rw [hv']
  clear hc hv hF hf hv' hs1 hs2 h1 hT hE hE2 hy hy1 h2c
  generalize e1 : c * y + -1 * q * x + c * x ^ 2 = D1 at *
  generalize e2 : c * y + q * x + c * x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.heads rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.heads rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_04Rule037XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #31: lowering the exponent of `f x` by two. -/
theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.conditions
      rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.body
      rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.result rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, -, hc, hn⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (-1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_quartic_trinomial a b c t))).const_mul
      (e * f * (c * (m + 4 * p + 3))⁻¹)).add (hΦ.const_mul (-(f ^ 2 * (c * (m + 4 * p + 3))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-1) hX0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_real : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_complex : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #32: lowering the exponent of `f x` by two, `b = 0`. -/
theorem rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.conditions
      rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.body
      rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.result rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, hc, hn⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (-1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_quartic_binomial a c t))).const_mul
      (e * f * (c * (m + 4 * p + 3))⁻¹)).add (hΦ.const_mul (-(f ^ 2 * (c * (m + 4 * p + 3))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-1) hX0 (show m + -1 = m + ((-1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate_holds_real : rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate_holds_complex : rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #33: raising the exponent of `f x` by two. -/
theorem rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.body
      rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.result rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_quartic_trinomial a b c t))).const_mul (d * (a * f * (m + 1))⁻¹)).add
      (hΦ.const_mul ((a * f ^ 2 * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #34: raising the exponent of `f x` by two, `b = 0`. -/
theorem rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.body
      rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.result rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨ha, -⟩, hm⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_quartic_binomial a c t))).const_mul (d * (a * f * (m + 1))⁻¹)).add
      (hΦ.const_mul ((a * f ^ 2 * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_complex : rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_real : rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion_holds_complex : rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion_holds_real : rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_complex : rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_real : rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion_holds_complex : rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion_holds_real : rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_complex : rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_real : rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion_holds_complex : rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion_holds_real : rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_complex : rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_real : rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_04Rule028XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_complex : rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_real : rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_complex : rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_real : rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy_holds_complex_integer_exponents : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy, rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h4 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy_holds_complex : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy, rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h4 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy_holds_real : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy, rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h4 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy_holds_real_integer_exponents : rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy, rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h3 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h4 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_04Rule033XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy_holds_complex_integer_exponents : rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy, rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h3 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy_holds_complex : rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy, rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h3 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy_holds_real : rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy, rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h3 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy_holds_real_integer_exponents : rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy, rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h2 := h (.int (.app2 .mul (.int 2) (.var "p"))) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h3 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      have h5 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_04Rule034XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h2 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h2 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h2 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction_holds_real_integer_exponents : rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h2 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_04Rule035XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      have h1 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_complex : rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      have h1 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_real : rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      have h1 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction_holds_real_integer_exponents : rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      have h1 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.2.2.4 #86, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:86"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202447
  description := "RUBI 1.2.2.4 #86"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:86" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#86"

theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate.body rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate.result rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, Hg1⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (H10)
  have hn2 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2)
        * (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2) * (b + 2 * c
        * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  have hn6 : 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 = 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1))
  refine ⟨⟨⟨H9, (L.rootDefined_of_nonneg _ Hg1), hn3⟩, H9, (L.rootDefined_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.rootDefined_of_nonneg _ Hg1), hn6⟩, (L.rootDefined_of_nonneg _ Hg1), hn6⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X2 * 2⁻¹ + c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule039XPowerTimesQuadraticBinomialOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.2.4 #87, with -a c ≥ 0. -/
def rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:87"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "a", "c"]
  conditions := [.ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 202448
  description := "RUBI 1.2.2.4 #87"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:87" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#87"

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate.conditions rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate.body rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate.result rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : c * (a + c * x ^ 4) ≠ 0 := by
    rw [show c * (a + c * x ^ 4) = c * (a + c * x ^ 4) by ring]
    exact mul_ne_zero (H6) (H8)
  have hn2 : c * x ^ 2 - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn3 : I.root (-1 * a * c) 2 + -1 * c * x ^ 2 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn4 : c * x ^ 2 + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (c * x ^ 2 - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn5 : I.root (-1 * a * c) 2 + c * x ^ 2 ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6))))
  refine ⟨⟨⟨H7, (L.rootDefined_of_nonneg _ Hg1), hn3⟩, H7, (L.rootDefined_of_nonneg _ Hg1), hn5⟩,
      ⟨⟨(L.rootDefined_of_nonneg _ Hg1), hn6⟩, (L.rootDefined_of_nonneg _ Hg1), hn6⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)))
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (-1 * a * c) 2 = X2 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X2 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 + -1 * c * x ^ 2 = D1 at *
  generalize eD2 : X2 + c * x ^ 2 = D2 at *
  generalize eD3 : X2 ^ 2 / -c + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_02_04Rule040XPowerTimesQuadraticBinomialOverQuarticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
