module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules001To076
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansion with non-degeneracy conditions (numerically checked) -/
def rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:4"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int 2))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "e", "f", "A", "B"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 13119
  description := "RUBI 4.1.7 #4"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:4" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#4"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate_holds_complex_integer_exponents : rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.conditions rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.body rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.result rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.integrals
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
  have hn4 : FieldInterpretation.complex.toInt? (4 : ℂ) = some 4 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 4
  have hn5 : FieldInterpretation.complex.toInt? (5 : ℂ) = some 5 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 5
  have hn6 : FieldInterpretation.complex.toInt? (6 : ℂ) = some 6 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 6
  have hn7 : FieldInterpretation.complex.toInt? (7 : ℂ) = some 7 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 7
  have hn8 : FieldInterpretation.complex.toInt? (8 : ℂ) = some 8 := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex 8
  have hmm3 : FieldInterpretation.complex.toInt? (-3 : ℂ) = some (-3) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-3)
  have hmm4 : FieldInterpretation.complex.toInt? (-4 : ℂ) = some (-4) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-4)
  have hmm5 : FieldInterpretation.complex.toInt? (-5 : ℂ) = some (-5) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-5)
  have hmm6 : FieldInterpretation.complex.toInt? (-6 : ℂ) = some (-6) := by simpa using FieldInterpretation.toInt?_cast FieldInterpretation.complex (-6)
  have dln : ∀ z : ℂ, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have dtan : ∀ z : ℂ, FieldInterpretation.complex.tanDefined z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dsec : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sec z ↔ Complex.cos z ≠ 0 := fun _ => Iff.rfl
  have dcsc : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csc z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcot : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .cot z ↔ Complex.sin z ≠ 0 := fun _ => Iff.rfl
  have dcsch : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .csch z ↔ Complex.sinh z ≠ 0 := fun _ => Iff.rfl
  have dtanh : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .tanh z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have dsech : ∀ z : ℂ, FieldInterpretation.complex.fnDefined .sech z ↔ Complex.cosh z ≠ 0 := fun _ => Iff.rfl
  have fsec : ∀ z : ℂ, FieldInterpretation.complex.fn .sec z = 1 / Complex.cos z := fun _ => rfl
  have fcsc : ∀ z : ℂ, FieldInterpretation.complex.fn .csc z = 1 / Complex.sin z := fun _ => rfl
  have fcot : ∀ z : ℂ, FieldInterpretation.complex.fn .cot z = Complex.cos z / Complex.sin z := fun z => Complex.cot_eq_cos_div_sin z
  have ftanh : ∀ z : ℂ, FieldInterpretation.complex.fn .tanh z = Complex.sinh z / Complex.cosh z := fun z => Complex.tanh_eq_sinh_div_cosh z
  have fsech : ∀ z : ℂ, FieldInterpretation.complex.fn .sech z = 1 / Complex.cosh z := fun _ => rfl
  have fcsch : ∀ z : ℂ, FieldInterpretation.complex.fn .csch z = 1 / Complex.sinh z := fun _ => rfl
  have fsinh : ∀ z : ℂ, FieldInterpretation.complex.fn .sinh z = Complex.sinh z := fun _ => rfl
  have fcosh : ∀ z : ℂ, FieldInterpretation.complex.fn .cosh z = Complex.cosh z := fun _ => rfl
  have ftan : ∀ z : ℂ, FieldInterpretation.complex.tan z = Complex.sin z / Complex.cos z := fun z => Complex.tan_eq_sin_div_cos z
  have fsin : ∀ z : ℂ, FieldInterpretation.complex.sin z = Complex.sin z := fun _ => rfl
  have fcos : ∀ z : ℂ, FieldInterpretation.complex.cos z = Complex.cos z := fun _ => rfl
  have fexp : ∀ z : ℂ, FieldInterpretation.complex.exp z = Complex.exp z := fun _ => rfl
  have drootC : ∀ z n : ℂ, FieldInterpretation.complex.root z n = ComplexFunctions.sqrt z := fun _ _ => rfl
  have drootDC : ∀ z n : ℂ, FieldInterpretation.complex.rootDefined z n ↔
      intValue? n = some 2 ∧ (z ∈ Complex.slitPlane ∨ z = 0) := fun _ _ => Iff.rfl
  have hiv2 : intValue? (2 : ℂ) = some 2 := by simpa using intValue?_intCast (α := ℂ) 2
  have fsq : ∀ z : ℂ, ComplexFunctions.sqrt z ^ 2 = z := fun z => Complex.cpow_ofNat_inv_pow z 2
  have fsqZ : ∀ z : ℂ, ComplexFunctions.sqrt z ^ (2 : ℤ) = z := fun z => by
    rw [zpow_ofNat]; exact Complex.cpow_ofNat_inv_pow z 2
  have fsqz : ∀ z : ℂ, ComplexFunctions.sqrt z = 0 ↔ z = 0 := by
    intro z
    constructor
    · intro h
      have h2 := Complex.cpow_ofNat_inv_pow z 2
      simp only [ComplexFunctions.sqrt] at h
      rw [h] at h2
      simpa using h2.symm
    · intro h
      subst h
      exact Complex.zero_cpow (by norm_num)
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.complex _ ((rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.integrals[0]!).2) ((rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.var "b") (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (skip <;> (simp_all; done))
    | (skip <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) (((-1) * env "B") / ((Real.sqrt (env "a" + (env "b" * ((Complex.sin (env "e" + (env "f" * t))) ^ 2)))) * env "b")) * (Real.sq_sqrt (show (0 : ℂ) ≤ (env "a" + (env "b" * ((Complex.sin (env "e" + (env "f" * t))) ^ 2))) by first | positivity | assumption | exact le_of_lt (by assumption))); field_simp; ring1)
    | (field_simp
       grind)

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate_holds_real_integer_exponents : rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.conditions rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.body
    rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.result rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.body →
      0 < env "a" + env "b" * Real.sin (env "e" + env "f" * w) ^ 2 := by
    intro w h
    simp [rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    have hs : Real.sqrt (env "a" + env "b" * Real.sin (env "e" + env "f" * w) ^ 2) ≠ 0 := by tauto
    exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs))
  have hQ0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, (hD w hw).le]
    · filter_upwards [hF] with w hw
      simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, (hD w hw).le, (hD w hw).ne']
  · filter_upwards with w
    simp [rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb]
  · simp only [rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") (Real.sqrt (env "a" + env "b" *
        Real.sin (env "e" + env "f" * t) ^ 2)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_two]
    have hΦ2' : HasDerivAt (Φ "I2") ((Real.sqrt (env "a" + env "b" *
        Real.sin (env "e" + env "f" * t) ^ 2))⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.result) =
        fun w => env "B" * (env "b")⁻¹ * Φ "I1" w +
          (env "A" * env "b" - env "a" * env "B") * (env "b")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate.body =
        (env "A" + env "B" * Real.sin (env "e" + env "f" * t) ^ 2) *
            (Real.sqrt (env "a" + env "b" * Real.sin (env "e" + env "f" * t) ^ 2))⁻¹ := by
      simp [rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hS2 : Real.sqrt (env "a" + env "b" * Real.sin (env "e" + env "f" * t) ^ 2) ^ 2 = env "a" +
        env "b" * Real.sin (env "e" + env "f" * t) ^ 2 := Real.sq_sqrt hQ0.le
    have hS0 : Real.sqrt (env "a" + env "b" * Real.sin (env "e" + env "f" * t) ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr hQ0).ne'
    generalize Real.sin (env "e" + env "f" * t) = s at hS2 hS0 ⊢
    generalize Real.sqrt (env "a" + env "b" * s ^ 2) = R at hS2 hS0 ⊢
    field_simp
    linear_combination env "B" * hS2

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansion_holds_complex_integer_exponents : rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansion, rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate]) (by simp)
    rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansion_holds_real_integer_exponents : rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate) rfl []
    (by simp [rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansion, rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate]) (by simp)
    rubi04_01_07Rule004QuadraticBinomialInSinOverSqrtOfQuadraticBinomialInSinExpansionNondegenerate_holds_real_integer_exponents
