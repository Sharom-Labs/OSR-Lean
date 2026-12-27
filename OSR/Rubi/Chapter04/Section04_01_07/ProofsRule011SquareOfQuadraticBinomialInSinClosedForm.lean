module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules001To076
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:10"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int 2))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 8) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "b"))) (.app2 .mul (.int 3) (.pow (.var "b") (.int 2)))) (.var "x")) (.pow (.int 8) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.int 8) (.var "a")) (.app2 .mul (.int 3) (.var "b")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.int 8) (.var "f")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 3))) (.pow (.app2 .mul (.int 4) (.var "f")) (.int (-1)))))
  independent := ["a", "b", "e", "f"]
  conditions := [.ne (.app2 .mul (.int 8) (.var "f")) (.int 0)]
  priority := 12655
  description := "RUBI 4.1.7 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:10" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#10"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate.conditions rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate.body rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate.result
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
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real _ (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.int 8) (.pow (.var "a") (.int 2))) (.app2 .mul (.app2 .mul (.int 8) (.var "a")) (.var "b"))) (.app2 .mul (.int 3) (.pow (.var "b") (.int 2)))) (.var "x")) (.pow (.int 8) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.int 8) (.var "a")) (.app2 .mul (.int 3) (.var "b")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.int 8) (.var "f")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 3))) (.pow (.app2 .mul (.int 4) (.var "f")) (.int (-1))))) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [fsin, rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate, Defined, eval, h2] at h0
  have hc0 := hcs (.ne (.app2 .mul (.int 8) (.var "f")) (.int 0)) (by simp [rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  refine ⟨?_, ?_, ?_⟩
  · simp [fsin, eval, IsDifferentiable, Expr.varList, hm1, h2, hn3, hc0]
  · simp [fsin, Defined, eval, hm1, h2, hn3, hc0]
  · simp [fsin, fcos, rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate, eval, derivativeExpr, hm1, h2, hm11, hn3, hn21, hn31]
    linear_combination (norm := skip) ((((3 : ℝ) * (env "b" ^ 2)) + ((6 : ℝ) * ((Real.sin (env "e" + (env "f" * t))) ^ 2) * (env "b" ^ 2)) + ((8 : ℝ) * env "a" * env "b")) / (8 : ℝ)) * (Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))); field_simp; ring1

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative

theorem Section04_01_07.complex_toInt_intCast (n : ℤ) : FieldInterpretation.complex.toInt? (n : ℂ) = some n :=
  FieldInterpretation.toInt?_cast _ n

theorem rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate.Holds .complex := by
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.complex rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate.body rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate.result ?_
  intro env hcs t _
  have hf := hcs (.ne (.app2 .mul (.int 8) (.var "f")) (.int 0)) (by simp [rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval] at hf
  have h1 : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := by simpa using Section04_01_07.complex_toInt_intCast 1
  have h2 : FieldInterpretation.complex.toInt? (2 : ℂ) = some 2 := by simpa using Section04_01_07.complex_toInt_intCast 2
  have h3 : FieldInterpretation.complex.toInt? (3 : ℂ) = some 3 := by simpa using Section04_01_07.complex_toInt_intCast 3
  have hn : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := by simpa using Section04_01_07.complex_toInt_intCast (-1)
  refine ⟨?_, ?_, ?_⟩
  · norm_num [rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate, IsDifferentiable, Expr.varList, eval, h2, h3, hn, hf]
  · norm_num [rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate, Defined, eval, h2, h3, hn, hf]
  · let z := env "e" + env "f" * t
    have h : FieldInterpretation.complex.sin z ^ 2 + FieldInterpretation.complex.cos z ^ 2 = 1 :=
      Complex.sin_sq_add_cos_sq z
    have h21 : FieldInterpretation.complex.toInt? (2 + -1 : ℂ) = some 1 := by rw [show (2+-1:ℂ)=1 by norm_num]; exact h1
    have h32 : FieldInterpretation.complex.toInt? (3 + -1 : ℂ) = some 2 := by rw [show (3+-1:ℂ)=2 by norm_num]; exact h2
    norm_num [rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate, eval, derivativeExpr, h2, h3, hn, h21, h32, h1]
    field_simp [hf]
    dsimp [z] at h
    linear_combination (4 * env "b" * (8 * env "a" + 3 * env "b" +
      6 * env "b" * (FieldInterpretation.complex.sin (env "e" + env "f" * t))^2)) * h

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedForm_holds_complex_integer_exponents : rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 8) (.var "f")) (.int 0))]
    (by simp [rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedForm, rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedForm_holds_real_integer_exponents : rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 8) (.var "f")) (.int 0))]
    (by simp [rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedForm, rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_07Rule011SquareOfQuadraticBinomialInSinClosedFormNondegenerate_holds_real_integer_exponents
