module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_01_01.StatedRules001To006
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.IntervalBounds
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate"; legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.1 (a+b arcsin(c x))^n:4"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "n"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9531
  description := "RUBI 5.1.1 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.1 (a+b arcsin(c x))^n:4" "5 Inverse trig functions/5.1 Inverse sine/5.1.1 (a+b arcsin(c x))^n.m#4"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option maxHeartbeats 3000000 in
/-- RUBI rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate_holds_real_integer_exponents : rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate.conditions rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate.body rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate.result rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate.integrals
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
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate.integrals.head!.2) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkn : FieldInterpretation.real.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [dacos, farccos, rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate, Defined, eval, hkn] at h0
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
  have hnegn1 : FieldInterpretation.real.toInt? (-(kn : ℝ) - 1) = some (-kn - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn1 : FieldInterpretation.real.toInt? (-(kn : ℝ) + 1) = some (-kn + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn2 : FieldInterpretation.real.toInt? (-(kn : ℝ) - 2) = some (-kn - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn2 : FieldInterpretation.real.toInt? (-(kn : ℝ) + 2) = some (-kn + 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegn3 : FieldInterpretation.real.toInt? (-(kn : ℝ) - 3) = some (-kn - 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpn3 : FieldInterpretation.real.toInt? (-(kn : ℝ) + 3) = some (-kn + 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln2 : FieldInterpretation.real.toInt? ((2 : ℝ) * (kn : ℝ)) = some (2 * kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn2 : FieldInterpretation.real.toInt? ((kn : ℝ) * 2) = some (kn * 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln3 : FieldInterpretation.real.toInt? ((3 : ℝ) * (kn : ℝ)) = some (3 * kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn3 : FieldInterpretation.real.toInt? ((kn : ℝ) * 3) = some (kn * 3) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmln4 : FieldInterpretation.real.toInt? ((4 : ℝ) * (kn : ℝ)) = some (4 * kn) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrn4 : FieldInterpretation.real.toInt? ((kn : ℝ) * 4) = some (kn * 4) :=
    (FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0n : FieldInterpretation.real.toInt? (-(kn : ℝ)) = some (-kn) :=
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
  have hbn1gt : kn < -1 := by
    have h := hcs (.gt (.int (-1)) (.var "n")) (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hen] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [dacos, farccos, rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate, Defined, eval, hen, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc1 := hcs (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)) (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  try simp only [hen] at hc1
  have hasnc : -1 < env "c" * t ∧ env "c" * t < 1 := by
    refine mem_Ioo_of_eventually_mul (by first | assumption | (simp_all; done) | tauto) ?_
    filter_upwards [hF] with v hv
    simp [dacos, farccos, rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate, Defined, eval] at hv
    first | tauto | (simp_all; done) | exact hv
  obtain ⟨hasncl, hasncr⟩ := hasnc
  have hasncq : env "c" ^ 2 * t ^ 2 < 1 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hen]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.real, farccos, eval, IsDifferentiable, Expr.varList, hm1, h2, hc1, hen, hqn2]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [dacos, drootD, hiv2, farccos, Defined, eval, hm1, h2, hc1, hen, hqn2]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.real, droot, farccos, Real.sqrt_eq_zero', rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2, hc1, hen, hqn2]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [dacos, droot, drootD, hiv2, farccos, Real.sqrt_eq_zero', rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate, Defined, eval, hm1, h2, hc1, hen, hqn2]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge kn 0 with hsn | hsn <;> ((try have : kn + -2 < 0 := by omega); (try have : 0 ≤ kn + -2 := by omega); (try have : -2 ≤ kn := by omega); (try have : kn < -2 := by omega); (try have : ¬ kn < -2 := by omega); (try have : ¬ kn + -2 < 0 := by omega); (try have : kn + -1 < 0 := by omega); (try have : 0 ≤ kn + -1 := by omega); (try have : -1 ≤ kn := by omega); (try have : kn < -1 := by omega); (try have : ¬ kn < -1 := by omega); (try have : ¬ kn + -1 < 0 := by omega); (try have : kn + 0 < 0 := by omega); (try have : 0 ≤ kn + 0 := by omega); (try have : 0 ≤ kn := by omega); (try have : kn < 0 := by omega); (try have : ¬ kn < 0 := by omega); (try have : ¬ kn + 0 < 0 := by omega); (try have : kn + 1 < 0 := by omega); (try have : 0 ≤ kn + 1 := by omega); (try have : 1 ≤ kn := by omega); (try have : kn < 1 := by omega); (try have : ¬ kn < 1 := by omega); (try have : ¬ kn + 1 < 0 := by omega); (try have : kn + 2 < 0 := by omega); (try have : 0 ≤ kn + 2 := by omega); (try have : 2 ≤ kn := by omega); (try have : kn < 2 := by omega); (try have : ¬ kn < 2 := by omega); (try have : ¬ kn + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [droot, farccos, rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hn21, hen, hqn2, FieldInterpretation.toInt?_cast]
    try have hqnm30 : (kn : ℝ) - 3 ≠ 0 := by exact_mod_cast (show kn - 3 ≠ 0 by omega)
    try have hqnm20 : (kn : ℝ) - 2 ≠ 0 := by exact_mod_cast (show kn - 2 ≠ 0 by omega)
    try have hqnm10 : (kn : ℝ) - 1 ≠ 0 := by exact_mod_cast (show kn - 1 ≠ 0 by omega)
    try have hqnp00 : (kn : ℝ) ≠ 0 := by exact_mod_cast (show kn ≠ 0 by omega)
    try have hqnp10 : (kn : ℝ) + 1 ≠ 0 := by exact_mod_cast (show kn + 1 ≠ 0 by omega)
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       grind)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.1 #4: raising `n` by 1. -/
theorem rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate.conditions
      rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate.body rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate.result
      rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hban := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hba.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbar2, hbas2] with x hba hbb hbar2 hbas2
    have hbb0 := K.ne_zero _ _ hbb
    have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbar2.self_of_nhds hbas2u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas20 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n * (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbar2 hbas2 hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate_holds_real : rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate_holds_off_all_cuts : rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate_holds_complex : rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy_holds_complex : rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy, rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy_holds_real : rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy, rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy_holds_real_integer_exponents : rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy, rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "n")) (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi05_01_01Rule004PowerOfLinearInArccosReductionListCopyNondegenerate_holds_real_integer_exponents
