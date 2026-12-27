module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules051To052WithLogByReduction
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology

def rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment (env : String → ℂ) (s : String) : ℂ :=
  if s = "n" then 1 else if s = "m" then 0 else env s

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:49"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sinh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x")))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.var "a") (.var "n")) (.int 0)]
  priority := 11976
  description := "RUBI 6.7.8 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:49" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#49"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- At n=1 and m=0 this claimed recurrence contains the previously refuted instance. -/
theorem rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate_not_holds_complex_integer_exponents : ¬ rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.Holds .complex := by
  intro bigger
  apply rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate_not_holds_complex_integer_exponents
  intro env guards t source
  have ha := guards (.ne (.var "a") (.int 0)) (by simp [rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex] at ha
  have cg : ∀ g ∈ rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions, g.Holds FieldInterpretation.complex (rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment env) := by
    normalise [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment,ha]
  have dom : ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.complex (Function.update (rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment env) "x" z) rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body := by
    filter_upwards [source] with z hz
    normalise [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate,rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate,Defined,eval,FieldInterpretation.complex,rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment] at hz ⊢
    exact hz
  have h := bigger (rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment env) cg t dom
  simpa [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate,rubi06_07_08Rule051SinhOfProductOfXAndLogTimesLogReductionNondegenerate,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.sharedSampleAssignment] using h

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)
  have hm2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)
  have h2 : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2
  have hm11 : FieldInterpretation.real.toInt? (-1 + -1 : ℝ) = some (-2) := by
    rw [show (-1 + -1 : ℝ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.real.toInt? (1 : ℝ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 1
  have hn3 : FieldInterpretation.real.toInt? (3 : ℝ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 3
  have hn21 : FieldInterpretation.real.toInt? (2 + -1 : ℝ) = some 1 := by rw [show (2 + -1 : ℝ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.real.toInt? (3 + -1 : ℝ) = some 2 := by rw [show (3 + -1 : ℝ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.real.toInt? (3 + -2 : ℝ) = some 1 := by rw [show (3 + -2 : ℝ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.real.toInt? (1 + -1 : ℝ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 0
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app1 .cosh (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "x") (.var "n"))) (.app1 .ln (.app2 .mul (.var "b") (.var "x"))))) (.pow (.app2 .mul (.var "a") (.var "n")) (.int (-1)))) (rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "n") (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dln, rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (km : ℝ)) = some (-1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.real.toInt? ((km : ℝ) + (-1 : ℝ)) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (km : ℝ)) = some (1 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.real.toInt? ((km : ℝ) + (1 : ℝ)) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (km : ℝ)) = some (-2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.real.toInt? ((km : ℝ) + (-2 : ℝ)) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (km : ℝ)) = some (2 + km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.real.toInt? ((km : ℝ) + (2 : ℝ)) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.real.toInt? ((km : ℝ) - 1) = some (km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.real.toInt? ((km : ℝ) - 2) = some (km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.real.toInt? ((km : ℝ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.real.toInt? ((km : ℝ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.real.toInt? ((km : ℝ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.real.toInt? ((km : ℝ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.real.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.real.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.real.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.real.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : FieldInterpretation.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dln, rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkn
  have hon1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kn : ℝ)) = some (-1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-1 : ℝ)) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kn : ℝ)) = some (1 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : FieldInterpretation.real.toInt? ((kn : ℝ) + (1 : ℝ)) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kn : ℝ)) = some (-2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : FieldInterpretation.real.toInt? ((kn : ℝ) + (-2 : ℝ)) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kn : ℝ)) = some (2 + kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : FieldInterpretation.real.toInt? ((kn : ℝ) + (2 : ℝ)) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : FieldInterpretation.real.toInt? ((kn : ℝ) - 1) = some (kn - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : FieldInterpretation.real.toInt? ((kn : ℝ) - 2) = some (kn - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn00 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + -2) = some (kn + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn01 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + -1) = some (kn + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn02 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + 1) = some (kn + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn03 : FieldInterpretation.real.toInt? ((kn : ℝ) + -2 + 2) = some (kn + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn10 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + -2) = some (kn + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn11 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + -1) = some (kn + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn12 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + 1) = some (kn + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn13 : FieldInterpretation.real.toInt? ((kn : ℝ) + -1 + 2) = some (kn + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn20 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + -2) = some (kn + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn21 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + -1) = some (kn + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn22 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + 1) = some (kn + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn23 : FieldInterpretation.real.toInt? ((kn : ℝ) + 1 + 2) = some (kn + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn30 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + -2) = some (kn + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn31 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + -1) = some (kn + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn32 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + 1) = some (kn + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwn33 : FieldInterpretation.real.toInt? ((kn : ℝ) + 2 + 2) = some (kn + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : FieldInterpretation.real.toInt? (env "n" + 1) = some (kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : FieldInterpretation.real.toInt? (env "n" + 2) = some (kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : FieldInterpretation.real.toInt? (env "n" + -1) = some (kn + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : FieldInterpretation.real.toInt? (env "n" + -2) = some (kn + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hzm : (km : ℝ) = (kn : ℝ) - 1 := by
    have h := hcs (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, (FieldInterpretation.real.toInt?_eq _ _).1 hkm, (FieldInterpretation.real.toInt?_eq _
        _).1 hkn] at h
    linear_combination h
  have hzim : km = kn - 1 := by exact_mod_cast hzm
  subst hzim
  have h0 := hF.self_of_nhds
  simp [dln, rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, hem, hen, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.app2 .mul (.var "a") (.var "n")) (.int 0)) (by simp [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  try simp only [hem, hen, Int.cast_eq_zero] at hc0 hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hen]
  · simp [DerivativeLaws.real, eval, IsDifferentiable, Expr.varList, hm1, hc1, hen, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dln, Defined, eval, hm1, hc1, hen, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto
  · simp [DerivativeLaws.real, rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, eval, IsDifferentiable, Expr.varList, hc0, hem, hen, hqn1, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : -2 ≤ kn := by omega); (try have : ¬ kn < -2 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> simp_all
  · simp [dln, rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, Defined, eval, hc0, hem, hen, hqn1, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, eval, derivativeExpr, hm1, hm11, hc0, hem, hen, hqn1, FieldInterpretation.toInt?_cast]
    try have hqnp00 : (kn : ℝ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    have hz0 : t ≠ 0 ∨ 0 ≤ kn + -1 := by
      rcases lt_or_ge (kn + -1) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show t ^ (kn) = t ^ (kn + -1) * t ^ 1 from by
      have := zpow_add_natCast_of_division_ring (t) (kn + -1) 1 hz0
      rwa [show kn + -1 + ((1 : ℕ) : ℤ) = kn by push_cast; ring] at this]
    try generalize t ^ (kn + -1) = P0
    try casesm* _ ∧ _
    field_simp
    grind

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.8 #49: rewriting as another integral. -/
theorem rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.conditions
      rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.body rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.result
      rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, ⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := lc.ln_ne _ hb5.self_of_nhds
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.cosh (a * P.pow x n * I.ln (b * x)) :=
    Filter.Eventually.of_forall fun _ => fc.cosh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_fun_comp (f := fun v => a * P.pow v n * I.ln (b * v)) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (hasDerivAt_fun_comp (f := fun v => b * v) (lc.ln _ hb3.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1]
  clear hb1 hb2 hb3 hb4 hb5 h1 hp1
  have hsc0 := fc.hsq (a * P.pow t n * I.ln (b * t))
  generalize I.fn UnaryOperation.sinh (a * P.pow t n * I.ln (b * t)) = sh1 at *
  generalize I.fn UnaryOperation.cosh (a * P.pow t n * I.ln (b * t)) = ch1 at *
  generalize P.pow t (n + (-1)) = W1 at *
  generalize I.ln (b * t) = ln1 at *
  generalize P.pow t n = W2 at *
  field_simp
  grind

theorem rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_real : rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_08Rule053XPowerTimesSinhOfProductOfXPowerAndLogTimesLogReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real

end

end OSR.Rubi
