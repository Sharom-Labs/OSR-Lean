module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules055To082WithPowersOfLinear
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:61"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "a")) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")))) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "f") (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.var "d")) (.var "e")) (.var "g")) (.var "m"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 4))) (.var "x")))))]
  independent := ["a", "c", "d", "e", "f", "g", "m", "p"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m"))),
    .or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p"))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)]
  priority := 18634
  description := "RUBI 1.2.1.3 #61"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:61" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p.m#61"

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals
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
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "a")) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")))) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkm, h2] at h0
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
  rcases hkp : FieldInterpretation.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkp, h2] at h0
  have hep : env "p" = (kp : ℝ) := (FieldInterpretation.real.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.real.toInt? ((-1 : ℝ) + (kp : ℝ)) = some (-1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-1 : ℝ)) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.real.toInt? ((1 : ℝ) + (kp : ℝ)) = some (1 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.real.toInt? ((kp : ℝ) + (1 : ℝ)) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.real.toInt? ((-2 : ℝ) + (kp : ℝ)) = some (-2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.real.toInt? ((kp : ℝ) + (-2 : ℝ)) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.real.toInt? ((2 : ℝ) + (kp : ℝ)) = some (2 + kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.real.toInt? ((kp : ℝ) + (2 : ℝ)) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.real.toInt? ((kp : ℝ) - 1) = some (kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.real.toInt? ((kp : ℝ) - 2) = some (kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -2) = some (kp + -2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + -1) = some (kp + -2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 1) = some (kp + -2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : FieldInterpretation.real.toInt? ((kp : ℝ) + -2 + 2) = some (kp + -2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -2) = some (kp + -1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + -1) = some (kp + -1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 1) = some (kp + -1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : FieldInterpretation.real.toInt? ((kp : ℝ) + -1 + 2) = some (kp + -1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -2) = some (kp + 1 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + -1) = some (kp + 1 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 1) = some (kp + 1 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : FieldInterpretation.real.toInt? ((kp : ℝ) + 1 + 2) = some (kp + 1 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -2) = some (kp + 2 + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + -1) = some (kp + 2 + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 1) = some (kp + 2 + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : FieldInterpretation.real.toInt? ((kp : ℝ) + 2 + 2) = some (kp + 2 + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.real.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.real.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.real.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.real.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by rw [(FieldInterpretation.real.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp1gt : kp < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hep] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, h2, hem, hep, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc0
  have hc4 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc4
  try simp only [hep] at hc0 hc4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, h2, hc0, hc4, hep]
  · simp [eval, IsDifferentiable, Expr.varList, hm1, h2, hc0, hc4, hem, hqm2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, h2, hc0, hc4, hem, hqm2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [DerivativeLaws.real, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, IsDifferentiable, Expr.varList, h2, hc4, hem, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, h2, hc4, hem, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hn21, hem, hqm2, hep, hqp2, FieldInterpretation.toInt?_cast]
    try have hqpm30 : (kp : ℝ) - 3 ≠ 0 := by exact_mod_cast (show kp - 3 ≠ 0 by omega)
    try have hqpm20 : (kp : ℝ) - 2 ≠ 0 := by exact_mod_cast (show kp - 2 ≠ 0 by omega)
    try have hqpm10 : (kp : ℝ) - 1 ≠ 0 := by exact_mod_cast (show kp - 1 ≠ 0 by omega)
    try have hqpp00 : (kp : ℝ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    have hz0 : (env "a" + (env "c" * (t ^ 2))) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "a" + (env "c" * (t ^ 2))) ^ (kp + 1) = (env "a" + (env "c" * (t ^ 2))) ^ (kp) * (env "a" + (env "c" * (t ^ 2))) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "c" * (t ^ 2)))) (kp) 1 hz0
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    try generalize (env "a" + (env "c" * (t ^ 2))) ^ (kp) = P0
    have hz1 : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "d" + (env "e" * t)) ^ (km + 1) = (env "d" + (env "e" * t)) ^ (km) * (env "d" + (env "e" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "d" + (env "e" * t))) (km) 1 hz1
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    try generalize (env "d" + (env "e" * t)) ^ (km) = P1
    try casesm* _ ∧ _
    field_simp
    grind

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals
  have hm1 : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-1)
  have hm2 : FieldInterpretation.complex.toInt? (-2 : ℂ) = some (-2) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-2)
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 2
  have hm11 : FieldInterpretation.complex.toInt? (-1 + -1 : ℂ) = some (-2) := by
    rw [show (-1 + -1 : ℂ) = -2 by norm_num]; exact hm2
  have hn1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 1
  have hn3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 3
  have hn21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2 + -1 : ℂ) = 1 by norm_num]; exact hn1
  have hn31 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3 + -1 : ℂ) = 2 by norm_num]; exact h2
  have hn32 : FieldInterpretation.complex.toInt? (3 + -2 : ℂ) = some 1 := by rw [show (3 + -2 : ℂ) = 1 by norm_num]; exact hn1
  have hn10 : FieldInterpretation.complex.toInt? (1 + -1 : ℂ) = some 0 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 0
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.var "a")) (.var "c")) (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g")))) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkm, h2] at h0
  have hem : env "m" = (km : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkm
  have hom1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (km : ℂ)) = some (-1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-1 : ℂ)) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (km : ℂ)) = some (1 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : FieldInterpretation.complex.toInt? ((km : ℂ) + (1 : ℂ)) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (km : ℂ)) = some (-2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : FieldInterpretation.complex.toInt? ((km : ℂ) + (-2 : ℂ)) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (km : ℂ)) = some (2 + km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : FieldInterpretation.complex.toInt? ((km : ℂ) + (2 : ℂ)) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : FieldInterpretation.complex.toInt? ((km : ℂ) - 1) = some (km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : FieldInterpretation.complex.toInt? ((km : ℂ) - 2) = some (km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm00 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -2) = some (km + -2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm01 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + -1) = some (km + -2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm02 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 1) = some (km + -2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm03 : FieldInterpretation.complex.toInt? ((km : ℂ) + -2 + 2) = some (km + -2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm10 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -2) = some (km + -1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm11 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + -1) = some (km + -1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm12 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 1) = some (km + -1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm13 : FieldInterpretation.complex.toInt? ((km : ℂ) + -1 + 2) = some (km + -1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm20 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -2) = some (km + 1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm21 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + -1) = some (km + 1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm22 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 1) = some (km + 1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm23 : FieldInterpretation.complex.toInt? ((km : ℂ) + 1 + 2) = some (km + 1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm30 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -2) = some (km + 2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm31 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + -1) = some (km + 2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm32 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 1) = some (km + 2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwm33 : FieldInterpretation.complex.toInt? ((km : ℂ) + 2 + 2) = some (km + 2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : FieldInterpretation.complex.toInt? (env "m" + 1) = some (km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : FieldInterpretation.complex.toInt? (env "m" + 2) = some (km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : FieldInterpretation.complex.toInt? (env "m" + -1) = some (km + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : FieldInterpretation.complex.toInt? (env "m" + -2) = some (km + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkp : FieldInterpretation.complex.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, hkp, h2] at h0
  have hep : env "p" = (kp : ℂ) := (FieldInterpretation.complex.toInt?_eq _ _).1 hkp
  have hop1 : FieldInterpretation.complex.toInt? ((-1 : ℂ) + (kp : ℂ)) = some (-1 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (-1 : ℂ)) = some (kp + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : FieldInterpretation.complex.toInt? ((1 : ℂ) + (kp : ℂ)) = some (1 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (1 : ℂ)) = some (kp + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : FieldInterpretation.complex.toInt? ((-2 : ℂ) + (kp : ℂ)) = some (-2 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (-2 : ℂ)) = some (kp + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : FieldInterpretation.complex.toInt? ((2 : ℂ) + (kp : ℂ)) = some (2 + kp) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : FieldInterpretation.complex.toInt? ((kp : ℂ) + (2 : ℂ)) = some (kp + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : FieldInterpretation.complex.toInt? ((kp : ℂ) - 1) = some (kp - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : FieldInterpretation.complex.toInt? ((kp : ℂ) - 2) = some (kp - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp00 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -2 + -2) = some (kp + -2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp01 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -2 + -1) = some (kp + -2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp02 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -2 + 1) = some (kp + -2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp03 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -2 + 2) = some (kp + -2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp10 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -1 + -2) = some (kp + -1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp11 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -1 + -1) = some (kp + -1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp12 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -1 + 1) = some (kp + -1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp13 : FieldInterpretation.complex.toInt? ((kp : ℂ) + -1 + 2) = some (kp + -1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp20 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 1 + -2) = some (kp + 1 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp21 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 1 + -1) = some (kp + 1 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp22 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 1 + 1) = some (kp + 1 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp23 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 1 + 2) = some (kp + 1 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp30 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 2 + -2) = some (kp + 2 + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp31 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 2 + -1) = some (kp + 2 + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp32 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 2 + 1) = some (kp + 2 + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hwp33 : FieldInterpretation.complex.toInt? ((kp : ℂ) + 2 + 2) = some (kp + 2 + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : FieldInterpretation.complex.toInt? (env "p" + 1) = some (kp + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : FieldInterpretation.complex.toInt? (env "p" + 2) = some (kp + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : FieldInterpretation.complex.toInt? (env "p" + -1) = some (kp + -1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : FieldInterpretation.complex.toInt? (env "p" + -2) = some (kp + -2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by rw [(FieldInterpretation.complex.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hbp1gt : kp < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, hep, Complex.ext_iff] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, h2, hem, hep, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc0
  have hc4 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc4
  try simp only [hep] at hc0 hc4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, h2, hc0, hc4, hep]
  · simp [eval, IsDifferentiable, Expr.varList, hm1, h2, hc0, hc4, hem, hqm2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, h2, hc0, hc4, hem, hqm2, hep, hqp2]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [DerivativeLaws.complex, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, IsDifferentiable, Expr.varList, h2, hc4, hem, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, Defined, eval, h2, hc4, hem, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hn21, hem, hqm2, hep, hqp2, FieldInterpretation.toInt?_cast]
    try have hqpm30 : (kp : ℂ) - 3 ≠ 0 := by exact_mod_cast (show kp - 3 ≠ 0 by omega)
    try have hqpm20 : (kp : ℂ) - 2 ≠ 0 := by exact_mod_cast (show kp - 2 ≠ 0 by omega)
    try have hqpm10 : (kp : ℂ) - 1 ≠ 0 := by exact_mod_cast (show kp - 1 ≠ 0 by omega)
    try have hqpp00 : (kp : ℂ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℂ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    have hz0 : (env "a" + (env "c" * (t ^ 2))) ≠ 0 ∨ 0 ≤ kp := by
      rcases lt_or_ge (kp) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "a" + (env "c" * (t ^ 2))) ^ (kp + 1) = (env "a" + (env "c" * (t ^ 2))) ^ (kp) * (env "a" + (env "c" * (t ^ 2))) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "c" * (t ^ 2)))) (kp) 1 hz0
      rwa [show kp + ((1 : ℕ) : ℤ) = kp + 1 by push_cast; ring] at this]
    try generalize (env "a" + (env "c" * (t ^ 2))) ^ (kp) = P0
    have hz1 : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; simp_all
      · exact Or.inr hzz
    try rw [show (env "d" + (env "e" * t)) ^ (km + 1) = (env "d" + (env "e" * t)) ^ (km) * (env "d" + (env "e" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "d" + (env "e" * t))) (km) 1 hz1
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    try generalize (env "d" + (env "e" * t)) ^ (km) = P1
    try casesm* _ ∧ _
    field_simp
    grind

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- #61: raising the exponent of the quadratic, keeping that of the linear factor. -/
theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, ⟨⟨ha, hc⟩, hp⟩, hr⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_pow_add_one K (f := fun v => d + e * v) hD0 (hasDerivAt_line d e t)).mul
    (hasDerivAt_pow_add_one K (f := fun v => a + c * v ^ 2) hQ0
    (hasDerivAt_add_mul_sq a c t))).mul
      (hasDerivAt_line (f * a * c * e + -(a * g * c * d)) (c * (c * d * f + a * e * g))
        t)).const_mul (-(2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹)).add
    (hΦ.const_mul ((2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply, K.pow_add_one m hDn, K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := 2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hc) hp) hr)
  generalize (2 * a * c * (p + 1) * (c * d ^ 2 + a * e ^ 2))⁻¹ = k0 at hk0 ⊢
  generalize P.pow (d + e * t) m = U, P.pow (a + c * t ^ 2) p = W
  linear_combination (-((f + g * t) * U * W)) * hk0

theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real_integer_exponents : rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.int 0))]
    (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h2 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "m")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h3 := h (.or (.or (.int (.var "m")) (.int (.var "p"))) (.int (.app2 .mul (.int 2) (.var "p")))) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_03Version4_16Rule061LinearPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real_integer_exponents
