module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules013To033WithPowersOfQuadraticBinomial
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReduction with non-degeneracy conditions (numerically checked) -/
def rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate : CalculusRule where
  id := "integration.rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15601
  description := "RUBI 5.3.4 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:24" "5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m#24"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.conditions rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.body rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.result rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.integrals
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
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.int 2) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkp : FieldInterpretation.real.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, Defined, eval, hkp, hm1, h2] at h0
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
  have hbp0gt : 0 < kp := by
    have h := hcs (.gt (.var "p") (.int 0)) (by simp [rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hep] at h
    exact_mod_cast h
  have h0 := hF.self_of_nhds
  simp [rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, Defined, eval, hm1, h2, hep, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc0
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc2
  try simp only [hep] at hc0 hc2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1]
  · simp [DerivativeLaws.real, eval, IsDifferentiable, Expr.varList, hm1, h2, hc0, hc2, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [Defined, eval, hm1, h2, hc0, hc2, hep, hqp2, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [DerivativeLaws.real, rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2, hc0, hc2, hep, hqp1]
    rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, Defined, eval, hm1, h2, hc0, hc2, hep, hqp1]
    rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> simp_all
  · simp [rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hn21, hc0, hep, hqp1, hqp2, FieldInterpretation.toInt?_cast]
    try have hqpp00 : (kp : ℝ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try have hqpp20 : (kp : ℝ) + 2 ≠ 0 := by exact_mod_cast (show kp + 2 ≠ 0 by omega)
    try have hqpp30 : (kp : ℝ) + 3 ≠ 0 := by exact_mod_cast (show kp + 3 ≠ 0 by omega)
    try casesm* _ ∧ _
    field_simp
    ring1

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #26: closed form. -/
theorem rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (atc : ArctanDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm.conditions
      rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm.body rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm.result := by
  intro env hcs t hF
  simp [rubi05_03_04Rule032LinearInArccotOverQuadraticBinomialToThreeHalvesClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  have he1 := hcs
  subst he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬c = 0 ∧ ¬d = 0) ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨
    P.powDefined (c * d * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbbi] with x hba hbb hbc hbd hbe hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbbi] with x hba hbb hbc hbd hbe hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, ?_⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind)).const_mul _).fun_neg).fun_add (((hasDerivAt_id' t).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind)))).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbbi
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.arctan ((c * t)⁻¹) = z2 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  have hbe_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbe0
  field_simp
  grind

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #24: lowering `p` by 1. -/
theorem rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.conditions
      rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.body rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.result
      rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬d + (c ^ 2 * d) * x ^ 2 = 0 ∨ P.powDefined
    (2 * d * (d + c ^ 2 * d * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + c ^ 2 * d * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add (((K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹))
    hd2.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 1) = P.pow (a + b * I.arctan ((c * t)⁻¹)) p
    * (a + b * I.arctan ((c * t)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W3 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz5
  grind

theorem rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_real : rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate.HoldsForAllExponents .real :=
  rubi05_03_04Rule030PowerOfLinearInArccotOverQuadraticBinomialSquaredReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real StrictOrderLaws.real

end

end OSR.Rubi
