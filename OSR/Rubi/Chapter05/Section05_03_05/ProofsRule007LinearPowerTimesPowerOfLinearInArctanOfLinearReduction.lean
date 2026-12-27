module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Semantics
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.int 1) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 11891
  description := "RUBI 5.3.5 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:7" "5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p.m#7"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option maxHeartbeats 3000000 in
/-- RUBI rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate.conditions rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate.body rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate.result rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate.integrals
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
  have hn4 : FieldInterpretation.real.toInt? (4 : ℝ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 4
  have hn5 : FieldInterpretation.real.toInt? (5 : ℝ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 5
  have hn6 : FieldInterpretation.real.toInt? (6 : ℝ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 6
  have hn7 : FieldInterpretation.real.toInt? (7 : ℝ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 7
  have hn8 : FieldInterpretation.real.toInt? (8 : ℝ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 8
  have hmm3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-3)
  have hmm4 : FieldInterpretation.real.toInt? (-4 : ℝ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-4)
  have hmm5 : FieldInterpretation.real.toInt? (-5 : ℝ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-5)
  have hmm6 : FieldInterpretation.real.toInt? (-6 : ℝ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-6)
  have dln : ∀ z : ℝ, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have dtan : ∀ z : ℝ, FieldInterpretation.real.tanDefined z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dasin : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arcsin z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have dacos : ∀ z : ℝ, FieldInterpretation.real.fnDefined .arccos z ↔ -1 ≤ z ∧ z ≤ 1 := fun _ => Iff.rfl
  have droot : ∀ z n : ℝ, FieldInterpretation.real.root z n = Real.sqrt z := fun _ _ => rfl
  have darctan : ∀ z : ℝ, FieldInterpretation.real.arctanDefined z ↔ True := fun _ => Iff.rfl
  have dsec : ∀ z : ℝ, FieldInterpretation.real.fnDefined .sec z ↔ Real.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℝ, FieldInterpretation.real.fnDefined .csc z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℝ, FieldInterpretation.real.fnDefined .cot z ↔ Real.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℝ, FieldInterpretation.real.fnDefined .csch z ↔ Real.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℝ, FieldInterpretation.real.fnDefined .tanh z ↔ True := fun _ => Iff.rfl
  have dsech : ∀ z : ℝ, FieldInterpretation.real.fnDefined .sech z ↔ True := fun _ => Iff.rfl
  have fsec : ∀ z : ℝ, FieldInterpretation.real.fn .sec z = 1 / Real.cos z := fun _ => rfl
  have fcsc : ∀ z : ℝ, FieldInterpretation.real.fn .csc z = 1 / Real.sin z := fun _ => rfl
  have fcot : ∀ z : ℝ, FieldInterpretation.real.fn .cot z = Real.cos z / Real.sin z := fun z => Real.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℝ, FieldInterpretation.real.fn .tanh z = Real.sinh z / Real.cosh z := fun z => Real.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℝ, FieldInterpretation.real.fn .sech z = 1 / Real.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℝ, FieldInterpretation.real.fn .csch z = 1 / Real.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℝ, FieldInterpretation.real.fn .sinh z = Real.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℝ, FieldInterpretation.real.fn .cosh z = Real.cosh z := fun _ => rfl
  have ftan : ∀ z : ℝ, FieldInterpretation.real.tan z = Real.sin z / Real.cos z := fun z => Real.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℝ, FieldInterpretation.real.sin z = Real.sin z := fun _ => rfl
  have fcos : ∀ z : ℝ, FieldInterpretation.real.cos z = Real.cos z := fun _ => rfl
  have fexp : ∀ z : ℝ, FieldInterpretation.real.exp z = Real.exp z := fun _ => rfl
  have drootD : ∀ z n : ℝ, FieldInterpretation.real.rootDefined z n ↔ intValue? n = some 2 ∧ 0 ≤ z := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℝ) = some 2 := by simpa using intValue?_intCast (α := ℝ) 2
  have farcsin : ∀ z : ℝ, FieldInterpretation.real.fn .arcsin z = Real.arcsin z := fun _ => rfl
  have farccos : ∀ z : ℝ, FieldInterpretation.real.fn .arccos z = Real.arccos z := fun _ => rfl
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.real.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [darctan, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate, Defined, eval, hkm] at h0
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
  have hnegm1 : FieldInterpretation.real.toInt? (-(km : ℝ) - 1) = some (-km - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : FieldInterpretation.real.toInt? (-(km : ℝ) + 1) = some (-km + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : FieldInterpretation.real.toInt? (-(km : ℝ) - 2) = some (-km - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : FieldInterpretation.real.toInt? (-(km : ℝ) + 2) = some (-km + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : FieldInterpretation.real.toInt? (-(km : ℝ) - 3) = some (-km - 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : FieldInterpretation.real.toInt? (-(km : ℝ) + 3) = some (-km + 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : FieldInterpretation.real.toInt? ((2 : ℝ) * (km : ℝ)) = some (2 * km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : FieldInterpretation.real.toInt? ((km : ℝ) * 2) = some (km * 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : FieldInterpretation.real.toInt? ((3 : ℝ) * (km : ℝ)) = some (3 * km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : FieldInterpretation.real.toInt? ((km : ℝ) * 3) = some (km * 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : FieldInterpretation.real.toInt? ((4 : ℝ) * (km : ℝ)) = some (4 * km) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : FieldInterpretation.real.toInt? ((km : ℝ) * 4) = some (km * 4) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : FieldInterpretation.real.toInt? (-(km : ℝ)) = some (-km) :=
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
    simp [darctan, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate, Defined, eval, hkp] at h0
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
  have hnegp1 : FieldInterpretation.real.toInt? (-(kp : ℝ) - 1) = some (-kp - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp1 : FieldInterpretation.real.toInt? (-(kp : ℝ) + 1) = some (-kp + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp2 : FieldInterpretation.real.toInt? (-(kp : ℝ) - 2) = some (-kp - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp2 : FieldInterpretation.real.toInt? (-(kp : ℝ) + 2) = some (-kp + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegp3 : FieldInterpretation.real.toInt? (-(kp : ℝ) - 3) = some (-kp - 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpp3 : FieldInterpretation.real.toInt? (-(kp : ℝ) + 3) = some (-kp + 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp2 : FieldInterpretation.real.toInt? ((2 : ℝ) * (kp : ℝ)) = some (2 * kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp2 : FieldInterpretation.real.toInt? ((kp : ℝ) * 2) = some (kp * 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp3 : FieldInterpretation.real.toInt? ((3 : ℝ) * (kp : ℝ)) = some (3 * kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp3 : FieldInterpretation.real.toInt? ((kp : ℝ) * 3) = some (kp * 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlp4 : FieldInterpretation.real.toInt? ((4 : ℝ) * (kp : ℝ)) = some (4 * kp) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrp4 : FieldInterpretation.real.toInt? ((kp : ℝ) * 4) = some (kp * 4) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0p : FieldInterpretation.real.toInt? (-(kp : ℝ)) = some (-kp) :=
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
    have h := hcs (.gt (.var "p") (.int 0)) (by simp [rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hep] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have hbm1gt : km < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "m")) (by simp [rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hem] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [darctan, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate, Defined, eval, hem, hep, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc4 := hcs (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc4
  try simp only [hem] at hc4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc4, hem]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.real, eval, IsDifferentiable, Expr.varList, hm1, hc4, hem, hqm2, hep, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [darctan, Defined, eval, hm1, hc4, hem, hqm2, hep, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.real, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2, hem, hqm2, hep, hqp1]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [darctan, rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate, Defined, eval, hm1, h2, hem, hqm2, hep, hqp1]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> rcases lt_or_ge kp 0 with hsp | hsp <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega); (try have : kp + -2 < 0 := by omega); (try have : 0 ≤ kp + -2 := by omega); (try have : -2 ≤ kp := by omega); (try have : kp < -2 := by omega); (try have : ¬ kp < -2 := by omega); (try have : ¬ kp + -2 < 0 := by omega); (try have : kp + -1 < 0 := by omega); (try have : 0 ≤ kp + -1 := by omega); (try have : -1 ≤ kp := by omega); (try have : kp < -1 := by omega); (try have : ¬ kp < -1 := by omega); (try have : ¬ kp + -1 < 0 := by omega); (try have : kp + 0 < 0 := by omega); (try have : 0 ≤ kp + 0 := by omega); (try have : 0 ≤ kp := by omega); (try have : kp < 0 := by omega); (try have : ¬ kp < 0 := by omega); (try have : ¬ kp + 0 < 0 := by omega); (try have : kp + 1 < 0 := by omega); (try have : 0 ≤ kp + 1 := by omega); (try have : 1 ≤ kp := by omega); (try have : kp < 1 := by omega); (try have : ¬ kp < 1 := by omega); (try have : ¬ kp + 1 < 0 := by omega); (try have : kp + 2 < 0 := by omega); (try have : 0 ≤ kp + 2 := by omega); (try have : 2 ≤ kp := by omega); (try have : kp < 2 := by omega); (try have : ¬ kp < 2 := by omega); (try have : ¬ kp + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [rubi05_03_05Rule007LinearPowerTimesPowerOfLinearInArctanOfLinearReductionListCopyNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hem, hqm2, hep, hqp1, FieldInterpretation.toInt?_cast]
    try have hqmm30 : (km : ℝ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℝ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℝ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℝ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℝ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqpp00 : (kp : ℝ) ≠ 0 := by exact_mod_cast (show kp ≠ 0 by omega)
    try have hqpp10 : (kp : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kp + 1 ≠ 0 by omega)
    try have hqpp20 : (kp : ℝ) + 2 ≠ 0 := by exact_mod_cast (show kp + 2 ≠ 0 by omega)
    try have hqpp30 : (kp : ℝ) + 3 ≠ 0 := by exact_mod_cast (show kp + 3 ≠ 0 by omega)
    have hz0 : (env "a" + (env "b" * (Real.arctan (env "c" + (env "d" * t))))) ≠ 0 ∨ 0 ≤ kp + -1 := Or.inr (by omega)
    set P0 := (env "a" + (env "b" * (Real.arctan (env "c" + (env "d" * t))))) ^ (kp + -1) with hP0
    have hz1 : (env "e" + (env "f" * t)) ≠ 0 ∨ 0 ≤ km := by
      rcases lt_or_ge (km) 0 with hzz | hzz
      · left; first | assumption | (simp_all; done) | tauto
      · exact Or.inr hzz
    try rw [show (env "e" + (env "f" * t)) ^ (km + 1) = (env "e" + (env "f" * t)) ^ (km) * (env "e" + (env "f" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "e" + (env "f" * t))) (km) 1 hz1
      rwa [show km + ((1 : ℕ) : ℤ) = km + 1 by push_cast; ring] at this]
    set P1 := (env "e" + (env "f" * t)) ^ (km) with hP1
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       grind)

end

end OSR.Rubi
