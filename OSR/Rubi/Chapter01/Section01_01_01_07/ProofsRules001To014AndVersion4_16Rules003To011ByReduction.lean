module

public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedRules001To014AndVersion4_16Rules003To011
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.General
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.7: proofs (core v2 layout, docs/core-v2.md) -/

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "A", "B"]
  conditions := [.ne (.var "b") (.int 0)]
  priority := 11933
  description := "RUBI 1.1.1.7 #12"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:12" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#12"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.conditions rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.body rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.result rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.integrals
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
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.complex _ ((rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.integrals[0]!).2) ((rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.var "b") (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, FieldInterpretation.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       grind)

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2))))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "A")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.var "e")) (.var "g")) (.var "m"))))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.var "a") (.var "B"))) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h")))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "g")) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "g"))) (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.var "h"))))))) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "B")) (.var "d")) (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.var "h")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "g")) (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "h"))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.var "h"))))))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "A", "B", "C", "m"]
  conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int 0)]
  priority := 12158
  description := "RUBI 1.1.1.7 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q:14" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.7 P(x) (a+b x)^m (c+d x)^n (e+f x)^p (g+h x)^q.m#14"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate_holds_complex_integer_exponents : rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.conditions rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.body rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.result rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.integrals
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
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.complex _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "C")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.int 2))) (.app2 .root (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int (-1)))) (rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hkm : FieldInterpretation.complex.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, hkm, hm1, h2] at h0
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
  have hnegm1 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 1) = some (-km - 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm1 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 1) = some (-km + 1) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm2 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 2) = some (-km - 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm2 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 2) = some (-km + 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegm3 : FieldInterpretation.complex.toInt? (-(km : ℂ) - 3) = some (-km - 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hnegpm3 : FieldInterpretation.complex.toInt? (-(km : ℂ) + 3) = some (-km + 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm2 : FieldInterpretation.complex.toInt? ((2 : ℂ) * (km : ℂ)) = some (2 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm2 : FieldInterpretation.complex.toInt? ((km : ℂ) * 2) = some (km * 2) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm3 : FieldInterpretation.complex.toInt? ((3 : ℂ) * (km : ℂ)) = some (3 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm3 : FieldInterpretation.complex.toInt? ((km : ℂ) * 3) = some (km * 3) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmlm4 : FieldInterpretation.complex.toInt? ((4 : ℂ) * (km : ℂ)) = some (4 * km) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hmrm4 : FieldInterpretation.complex.toInt? ((km : ℂ) * 4) = some (km * 4) :=
    (FieldInterpretation.complex.toInt?_eq _ _).2 (by push_cast; ring)
  have hneg0m : FieldInterpretation.complex.toInt? (-(km : ℂ)) = some (-km) :=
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
  have hbm0gt : 0 < km := by
    have h := hcs (.gt (.var "m") (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate])
    simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, FieldInterpretation.complex, hem, Complex.ext_iff] at h
    first
    | exact_mod_cast h
    | exact_mod_cast h.2.2
    | exact_mod_cast h.2
    | (obtain ⟨-, -, h⟩ := h; exact_mod_cast h)
    | (rcases h with h | h <;> first | exact_mod_cast h.le | exact_mod_cast h.ge | exact_mod_cast h.2.2.le | exact_mod_cast h.symm.le | exact_mod_cast h.symm.ge)
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc2 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  try simp only [hem, Int.cast_eq_zero, ne_eq] at hc2
  have hsl0 : eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval FieldInterpretation.complex (Function.update env "x" v) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (hasStrictDerivAt_eval DerivativeLaws.complex "x" env t (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (by first | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]; done) | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hz hd
      first | grind | grind [Complex.sin_sq_add_cos_sq, Complex.cosh_sq_sub_sinh_sq] | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  have hsn0 : ComplexFunctions.sqrt (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hsl0 hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hsq0 hsn0
  obtain ⟨s0, hS0⟩ : ∃ s, ComplexFunctions.sqrt (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) = s := ⟨_, rfl⟩
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hS0
  simp only [hS0] at hsq0 hsn0
  have hsl1 : eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval FieldInterpretation.complex (Function.update env "x" v) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (hasStrictDerivAt_eval DerivativeLaws.complex "x" env t (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (by first | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]; done) | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hz hd
      first | grind | grind [Complex.sin_sq_add_cos_sq, Complex.cosh_sq_sub_sinh_sq] | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz1 := Complex.slitPlane_ne_zero hsl1
  have hsq1 := fsq (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))
  have hsn1 : ComplexFunctions.sqrt (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) ≠ 0 := (fsqz _).not.mpr hnz1
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hsl1 hnz1
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hsq1 hsn1
  obtain ⟨s1, hS1⟩ : ∃ s, ComplexFunctions.sqrt (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) = s := ⟨_, rfl⟩
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hS1
  simp only [hS1] at hsq1 hsn1
  have hsl2 : eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval FieldInterpretation.complex (Function.update env "x" v) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) (hasStrictDerivAt_eval DerivativeLaws.complex "x" env t (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (by first | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]; done) | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hz hd
      first | grind | grind [Complex.sin_sq_add_cos_sq, Complex.cosh_sq_sub_sinh_sq] | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz2 := Complex.slitPlane_ne_zero hsl2
  have hsq2 := fsq (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  have hsn2 : ComplexFunctions.sqrt (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) ≠ 0 := (fsqz _).not.mpr hnz2
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hsl2 hnz2
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hsq2 hsn2
  obtain ⟨s2, hS2⟩ : ∃ s, ComplexFunctions.sqrt (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x")))) = s := ⟨_, rfl⟩
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast] at hS2
  simp only [hS2] at hsq2 hsn2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hS0, hS1, hS2, DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, hS2, DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, hS2, DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, hS2, DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, hS2, DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hkm, hkmp1, hkmp2, hkmm1, hkmm2, hem, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try (first
    | assumption
    | (simp_all; done)
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> (simp_all; done))
    | (rcases lt_or_ge km 0 with hsm | hsm <;> ((try have : km + -2 < 0 := by omega); (try have : 0 ≤ km + -2 := by omega); (try have : -2 ≤ km := by omega); (try have : km < -2 := by omega); (try have : ¬ km < -2 := by omega); (try have : ¬ km + -2 < 0 := by omega); (try have : km + -1 < 0 := by omega); (try have : 0 ≤ km + -1 := by omega); (try have : -1 ≤ km := by omega); (try have : km < -1 := by omega); (try have : ¬ km < -1 := by omega); (try have : ¬ km + -1 < 0 := by omega); (try have : km + 0 < 0 := by omega); (try have : 0 ≤ km + 0 := by omega); (try have : 0 ≤ km := by omega); (try have : km < 0 := by omega); (try have : ¬ km < 0 := by omega); (try have : ¬ km + 0 < 0 := by omega); (try have : km + 1 < 0 := by omega); (try have : 0 ≤ km + 1 := by omega); (try have : 1 ≤ km := by omega); (try have : km < 1 := by omega); (try have : ¬ km < 1 := by omega); (try have : ¬ km + 1 < 0 := by omega); (try have : km + 2 < 0 := by omega); (try have : 0 ≤ km + 2 := by omega); (try have : 2 ≤ km := by omega); (try have : km < 2 := by omega); (try have : ¬ km < 2 := by omega); (try have : ¬ km + 2 < 0 := by omega)) <;> tauto)
    | (norm_cast; omega)
    | (simp_all; norm_cast; omega)
    | positivity
    | (simp_all; positivity)
    | (constructorm* _ ∧ _ <;> first | assumption | (simp_all; done) | (norm_cast; omega) | nlinarith | (left; assumption) | (right; omega) | (left; apply_assumption; omega) | (intro; apply_assumption; omega) | tauto)
    | tauto)
  · simp [hS0, hS1, hS2, DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc2, hem, hsm1, hsm2, hmlm2, hmlm3, hmlm4, hmrm2, hmrm3, hmrm4, hneg0m, hnegm1, hnegm2, hnegm3, hnegpm1, hnegpm2, hnegpm3, hwm00, hwm01, hwm02, hwm03, hwm10, hwm11, hwm12, hwm13, hwm20, hwm21, hwm22, hwm23, hwm30, hwm31, hwm32, hwm33, hom1, hqm1, hom2, hqm2, hom3, hqm3, hom4, hqm4, FieldInterpretation.toInt?_cast]
    try have hqmm30 : (km : ℂ) - 3 ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm31 : -3 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 3 ≠ 0 by omega)
    try have hqmm20 : (km : ℂ) - 2 ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm21 : -2 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 2 ≠ 0 by omega)
    try have hqmm10 : (km : ℂ) - 1 ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmm11 : -1 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km - 1 ≠ 0 by omega)
    try have hqmp00 : (km : ℂ) ≠ 0 := by exact_mod_cast (show km ≠ 0 by omega)
    try have hqmp10 : (km : ℂ) + 1 ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp11 : 1 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 1 ≠ 0 by omega)
    try have hqmp20 : (km : ℂ) + 2 ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp21 : 2 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 2 ≠ 0 by omega)
    try have hqmp30 : (km : ℂ) + 3 ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try have hqmp31 : 3 + (km : ℂ) ≠ 0 := by exact_mod_cast (show km + 3 ≠ 0 by omega)
    try rw [show (-1 + km : ℤ) = km + -1 by ring]
    try rw [show (km - 1 : ℤ) = km + -1 by ring]
    try rw [show (-1 + km : ℤ) = km + -1 by ring]
    try rw [show (km + -2 + 1 : ℤ) = km + -1 by ring]
    try rw [show (km + 1 + -2 : ℤ) = km + -1 by ring]
    try rw [show (-2 + (km + 1) : ℤ) = km + -1 by ring]
    try rw [show (1 + (km + -2) : ℤ) = km + -1 by ring]
    try rw [show (km + -2 + 2 : ℤ) = km by ring]
    try rw [show (km + -1 + 1 : ℤ) = km by ring]
    try rw [show (km + 1 + -1 : ℤ) = km by ring]
    try rw [show (km + 2 + -2 : ℤ) = km by ring]
    try rw [show (-2 + (km + 2) : ℤ) = km by ring]
    try rw [show (-1 + (km + 1) : ℤ) = km by ring]
    try rw [show (1 + (km + -1) : ℤ) = km by ring]
    try rw [show (2 + (km + -2) : ℤ) = km by ring]
    first
    | (have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km + -1 := by
        first
        | exact Or.inr (by omega)
        | (rcases lt_or_ge (km + -1) 0 with hzz | hzz
           · left; first | assumption | (simp_all; done) | tauto
           · exact Or.inr hzz))
    | (rcases ne_or_eq ((env "a" + (env "b" * t))) 0 with hb0 | hb0
       on_goal 2 =>
         first
         | (simp only [hb0, zero_zpow_eq] at *
            split_ifs <;> first | (exfalso; omega) | (field_simp; ring1) | (simp_all; done) | grind)
         | grind
       have hz0 : (env "a" + (env "b" * t)) ≠ 0 ∨ 0 ≤ km + -1 := Or.inl hb0)
    try rw [show (env "a" + (env "b" * t)) ^ (km) = (env "a" + (env "b" * t)) ^ (km + -1) * (env "a" + (env "b" * t)) ^ 1 from by
      have := zpow_add_natCast_of_division_ring ((env "a" + (env "b" * t))) (km + -1) 1 hz0
      rwa [show km + -1 + ((1 : ℕ) : ℤ) = km by push_cast; ring] at this]
    set P0 := (env "a" + (env "b" * t)) ^ (km + -1) with hP0
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) ((((-3) * env "C" * env "f" * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * (env "a" ^ 2)) + ((-3) * env "C" * env "h" * P0 * ((ComplexFunctions.sqrt (env "e" + (env "f" * t))) ^ 2) * (env "a" ^ 2)) + ((-3) * env "C" * env "f" * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * (env "b" ^ 2) * (t ^ 2)) + ((-3) * env "C" * env "h" * P0 * ((ComplexFunctions.sqrt (env "e" + (env "f" * t))) ^ 2) * (env "b" ^ 2) * (t ^ 2)) + ((-2) * env "C" * env "f" * (km : ℂ) * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * (env "a" ^ 2)) + ((-2) * env "C" * env "h" * (km : ℂ) * P0 * ((ComplexFunctions.sqrt (env "e" + (env "f" * t))) ^ 2) * (env "a" ^ 2)) + ((-6) * env "C" * env "a" * env "b" * env "f" * t * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2)) + ((-6) * env "C" * env "a" * env "b" * env "h" * t * P0 * ((ComplexFunctions.sqrt (env "e" + (env "f" * t))) ^ 2)) + ((-6) * env "C" * env "a" * env "b" * (km : ℂ) * P0 * ((ComplexFunctions.sqrt (env "e" + (env "f" * t))) ^ 2) * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2)) + ((-6) * env "C" * (km : ℂ) * t * P0 * ((ComplexFunctions.sqrt (env "e" + (env "f" * t))) ^ 2) * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * (env "b" ^ 2)) + ((-4) * env "C" * env "a" * env "b" * P0 * ((ComplexFunctions.sqrt (env "e" + (env "f" * t))) ^ 2) * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * ((km : ℂ) ^ 2)) + ((-4) * env "C" * t * P0 * ((ComplexFunctions.sqrt (env "e" + (env "f" * t))) ^ 2) * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * (env "b" ^ 2) * ((km : ℂ) ^ 2)) + ((-2) * env "C" * env "f" * (km : ℂ) * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * (env "b" ^ 2) * (t ^ 2)) + ((-2) * env "C" * env "h" * (km : ℂ) * P0 * ((ComplexFunctions.sqrt (env "e" + (env "f" * t))) ^ 2) * (env "b" ^ 2) * (t ^ 2)) + ((-4) * env "C" * env "a" * env "b" * env "f" * (km : ℂ) * t * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2)) + ((-4) * env "C" * env "a" * env "b" * env "h" * (km : ℂ) * t * P0 * ((ComplexFunctions.sqrt (env "e" + (env "f" * t))) ^ 2))) / ((ComplexFunctions.sqrt (env "c" + (env "d" * t))) * (ComplexFunctions.sqrt (env "e" + (env "f" * t))) * (ComplexFunctions.sqrt (env "g" + (env "h" * t))) * env "d" * env "f" * env "h" * ((3 : ℂ) + ((2 : ℂ) * (km : ℂ))) * (((3 : ℂ) * env "a") + ((2 : ℂ) * env "a" * (km : ℂ)) + ((3 : ℂ) * env "b" * t) + ((2 : ℂ) * env "b" * (km : ℂ) * t)))) * (fsq (env "c" + (env "d" * t))) + ((((-3) * env "C" * env "c" * env "h" * P0 * (env "a" ^ 2)) + ((-3) * env "C" * env "d" * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * (env "a" ^ 2)) + ((-3) * env "C" * env "c" * env "h" * P0 * (env "b" ^ 2) * (t ^ 2)) + ((-3) * env "C" * env "d" * env "h" * t * P0 * (env "a" ^ 2)) + ((-3) * env "C" * env "d" * env "h" * P0 * (env "b" ^ 2) * (t ^ 3)) + ((-3) * env "C" * env "d" * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * (env "b" ^ 2) * (t ^ 2)) + ((-2) * env "C" * env "c" * env "h" * (km : ℂ) * P0 * (env "a" ^ 2)) + ((-2) * env "C" * env "d" * (km : ℂ) * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * (env "a" ^ 2)) + ((-8) * env "C" * env "d" * (km : ℂ) * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * (env "b" ^ 2) * (t ^ 2)) + ((-6) * env "C" * env "a" * env "b" * env "c" * env "h" * t * P0) + ((-6) * env "C" * env "a" * env "b" * env "c" * (km : ℂ) * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2)) + ((-6) * env "C" * env "a" * env "b" * env "d" * env "h" * P0 * (t ^ 2)) + ((-6) * env "C" * env "a" * env "b" * env "d" * t * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2)) + ((-6) * env "C" * env "c" * (km : ℂ) * t * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * (env "b" ^ 2)) + ((-4) * env "C" * env "a" * env "b" * env "c" * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * ((km : ℂ) ^ 2)) + ((-4) * env "C" * env "c" * t * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * (env "b" ^ 2) * ((km : ℂ) ^ 2)) + ((-4) * env "C" * env "d" * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * (env "b" ^ 2) * ((km : ℂ) ^ 2) * (t ^ 2)) + ((-2) * env "C" * env "c" * env "h" * (km : ℂ) * P0 * (env "b" ^ 2) * (t ^ 2)) + ((-2) * env "C" * env "d" * env "h" * (km : ℂ) * t * P0 * (env "a" ^ 2)) + ((-2) * env "C" * env "d" * env "h" * (km : ℂ) * P0 * (env "b" ^ 2) * (t ^ 3)) + ((-10) * env "C" * env "a" * env "b" * env "d" * (km : ℂ) * t * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2)) + ((-4) * env "C" * env "a" * env "b" * env "c" * env "h" * (km : ℂ) * t * P0) + ((-4) * env "C" * env "a" * env "b" * env "d" * env "h" * (km : ℂ) * P0 * (t ^ 2)) + ((-4) * env "C" * env "a" * env "b" * env "d" * t * P0 * ((ComplexFunctions.sqrt (env "g" + (env "h" * t))) ^ 2) * ((km : ℂ) ^ 2))) / ((ComplexFunctions.sqrt (env "c" + (env "d" * t))) * (ComplexFunctions.sqrt (env "e" + (env "f" * t))) * (ComplexFunctions.sqrt (env "g" + (env "h" * t))) * env "d" * env "f" * env "h" * ((3 : ℂ) + ((2 : ℂ) * (km : ℂ))) * (((3 : ℂ) * env "a") + ((2 : ℂ) * env "a" * (km : ℂ)) + ((3 : ℂ) * env "b" * t) + ((2 : ℂ) * env "b" * (km : ℂ) * t)))) * (fsq (env "e" + (env "f" * t))) + ((((-3) * env "C" * env "c" * env "f" * P0 * (env "a" ^ 2)) + ((-3) * env "C" * env "d" * env "e" * P0 * (env "a" ^ 2)) + ((-6) * env "C" * env "d" * env "f" * t * P0 * (env "a" ^ 2)) + ((-6) * env "C" * env "d" * env "f" * P0 * (env "b" ^ 2) * (t ^ 3)) + ((-3) * env "C" * env "c" * env "f" * P0 * (env "b" ^ 2) * (t ^ 2)) + ((-3) * env "C" * env "d" * env "e" * P0 * (env "b" ^ 2) * (t ^ 2)) + ((-2) * env "C" * env "c" * env "f" * (km : ℂ) * P0 * (env "a" ^ 2)) + ((-2) * env "C" * env "d" * env "e" * (km : ℂ) * P0 * (env "a" ^ 2)) + ((-12) * env "C" * env "a" * env "b" * env "d" * env "f" * P0 * (t ^ 2)) + ((-10) * env "C" * env "d" * env "f" * (km : ℂ) * P0 * (env "b" ^ 2) * (t ^ 3)) + ((-8) * env "C" * env "c" * env "f" * (km : ℂ) * P0 * (env "b" ^ 2) * (t ^ 2)) + ((-8) * env "C" * env "d" * env "e" * (km : ℂ) * P0 * (env "b" ^ 2) * (t ^ 2)) + ((-6) * env "C" * env "a" * env "b" * env "c" * env "e" * (km : ℂ) * P0) + ((-6) * env "C" * env "a" * env "b" * env "c" * env "f" * t * P0) + ((-6) * env "C" * env "a" * env "b" * env "d" * env "e" * t * P0) + ((-6) * env "C" * env "c" * env "e" * (km : ℂ) * t * P0 * (env "b" ^ 2)) + ((-4) * env "C" * env "a" * env "b" * env "c" * env "e" * P0 * ((km : ℂ) ^ 2)) + ((-4) * env "C" * env "c" * env "e" * t * P0 * (env "b" ^ 2) * ((km : ℂ) ^ 2)) + ((-4) * env "C" * env "c" * env "f" * P0 * (env "b" ^ 2) * ((km : ℂ) ^ 2) * (t ^ 2)) + ((-4) * env "C" * env "d" * env "e" * P0 * (env "b" ^ 2) * ((km : ℂ) ^ 2) * (t ^ 2)) + ((-4) * env "C" * env "d" * env "f" * (km : ℂ) * t * P0 * (env "a" ^ 2)) + ((-4) * env "C" * env "d" * env "f" * P0 * (env "b" ^ 2) * ((km : ℂ) ^ 2) * (t ^ 3)) + ((-14) * env "C" * env "a" * env "b" * env "d" * env "f" * (km : ℂ) * P0 * (t ^ 2)) + ((-10) * env "C" * env "a" * env "b" * env "c" * env "f" * (km : ℂ) * t * P0) + ((-10) * env "C" * env "a" * env "b" * env "d" * env "e" * (km : ℂ) * t * P0) + ((-4) * env "C" * env "a" * env "b" * env "c" * env "f" * t * P0 * ((km : ℂ) ^ 2)) + ((-4) * env "C" * env "a" * env "b" * env "d" * env "e" * t * P0 * ((km : ℂ) ^ 2)) + ((-4) * env "C" * env "a" * env "b" * env "d" * env "f" * P0 * ((km : ℂ) ^ 2) * (t ^ 2))) / ((ComplexFunctions.sqrt (env "c" + (env "d" * t))) * (ComplexFunctions.sqrt (env "e" + (env "f" * t))) * (ComplexFunctions.sqrt (env "g" + (env "h" * t))) * env "d" * env "f" * env "h" * ((3 : ℂ) + ((2 : ℂ) * (km : ℂ))) * (((3 : ℂ) * env "a") + ((2 : ℂ) * env "a" * (km : ℂ)) + ((3 : ℂ) * env "b" * t) + ((2 : ℂ) * env "b" * (km : ℂ) * t)))) * (fsq (env "g" + (env "h" * t))); field_simp; ring1)
    | (field_simp
       first | grind | grind [Complex.sin_sq_add_cos_sq] | (try ring_nf at *); grind)

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1500000 in
theorem rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate_holds_real_integer_exponents : rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.conditions rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.body rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.result rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfInTrinomialSupport rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.result) (rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have hh := hF.self_of_nhds
    simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, hm] at hh
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  have hmPred : FieldInterpretation.real.toInt? (env "m" + -1) = some (m + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have hmSucc : FieldInterpretation.real.toInt? (env "m" + 1) = some (m + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [em]; push_cast; ring)
  have cond1 := hcs (rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.conditions[1]!) (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate])
  norm_num [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em] at cond1
  have cond2 := hcs (rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate.conditions[2]!) (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate])
  norm_num [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em] at cond2
  have hmpos : 0 < m := by exact_mod_cast cond1
  have rt (x : ℝ) : FieldInterpretation.real.root x 2 = Real.sqrt x := rfl
  have rd (x : ℝ) : FieldInterpretation.real.rootDefined x 2 ↔ 0 ≤ x := by
    change intValue? (2:ℝ) = some 2 ∧ 0 ≤ x ↔ _
    have h := intValue?_intCast (α := ℝ) 2
    norm_num at h
    simp [h]
  have h0 := hF.self_of_nhds
  norm_num [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, Defined, eval, hm, hmPred, hmSucc, rt,rd] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, Defined, IsDifferentiable, DerivativeLaws.real, derivativeExpr, eval, Expr.varList, hm, hmPred, hmSucc, rt,rd]
  all_goals try solve | grind -ring (splits := 5)
  rw [em, ← Toolkit.real_zpow_add_neg_one_mul (env "a" + env "b"*t) m (by omega) (by omega)]
  generalize (env "a" + env "b"*t)^(m + -1) = P
  have hC := Real.sq_sqrt (show 0 ≤ env "c" + env "d"*t by assumption)
  have hE := Real.sq_sqrt (show 0 ≤ env "e" + env "f"*t by assumption)
  have hG := Real.sq_sqrt (show 0 ≤ env "g" + env "h"*t by assumption)
  generalize Real.sqrt (env "c"+env "d"*t) = u at *
  generalize Real.sqrt (env "e"+env "f"*t) = v at *
  generalize Real.sqrt (env "g"+env "h"*t) = w at *
  field_simp [*]
  rw [show env "c" = u^2 - env "d"*t by linarith only [hC],
      show env "e" = v^2 - env "f"*t by linarith only [hE],
      show env "g" = w^2 - env "h"*t by linarith only [hG]]
  ring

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
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.conditions rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.body rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.result rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.integrals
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
  have droot : ∀ z n : ℝ, FieldInterpretation.real.root z n = Real.sqrt z := fun _ _ => rfl
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.integrals[0]!).2) ((rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .add (.app2 .mul (.var "A") (.var "b")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "B"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "B") (.pow (.var "b") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, Real.sqrt_eq_zero', rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, Defined, eval, hm1] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc0]
  · simp [Defined, eval, hm1, hc0]
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, Defined, eval, hm1]
    simp_all
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, Defined, eval, hm1]
    simp_all
  · simp [droot, rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate, eval, hm1]
    field_simp
    grind

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.1.1.7 #13 fails over `ℝ` at `A = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction_not_holds_real : ¬rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction h (by simp [rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction, List.lookup])
    (fun s => if s = "A" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_07Rule008LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction] at hΦ

/-- 1.1.1.7 #19 fails over `ℝ` at `A = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction_not_holds_real : ¬rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction h (by simp [rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, List.lookup])
    (fun s => if s = "A" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_07Rule014LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction] at hΦ

/-- 1.1.1.7 #18 fails over `ℝ` at `A = 0`, `m = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction_not_holds_real : ¬rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction h (by simp [rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, List.lookup])
    (fun s => if s = "A" then 0 else if s = "m" then -2 else 1)
    (by real_defined [rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_07Rule013LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction] at hΦ

end

section
open OSR OSR.Calculus

/-- `r1117c6` with the conditions `d ≠ 0`, `f ≠ 0`, `h ≠ 0` and `2 m + 1 ≠ 0`. -/
def rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionCopy with
    id := "integration.rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate"
    conditions := rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionCopy.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "m"))
      (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.7 #6: lowering `m` by 2. -/
theorem rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate.conditions
      rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate.body
        rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate.result
      rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2, hn3, hn4⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c + d * v) (ic.root _ hbb.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (ic.root _ hbc.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (hasDerivAt_fun_comp (f := fun v => g + h * v) (ic.root _ hbd.self_of_nhds (by grind))
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t) (m + (-2)) = P.pow (a + b * t) m / (a + b * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + (-2)) = W2 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_real : rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_complex : rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1117r11` with the conditions `d ≠ 0`, `f ≠ 0`, `h ≠ 0` and `2 m + 3 ≠ 0`. -/
def rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate : CalculusRule :=
  { rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting with
    id := rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting.id ++ "Nondegenerate"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.var "m") (.int 0)] ++ [.ne (.var "d") (.int 0), .ne
      (.var "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var
      "m")) (.int 3)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.7 #11: lowering `m` by 1. -/
theorem rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate.conditions
      rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate.body
        rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate.result
      rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate, rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 hp1
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W2 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : 2 * m + 3 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_real : rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_complex : rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0))]
    (by simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction, rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionCopy]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0))]
    (by simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction, rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate, rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionCopy]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction])
      have h1 := h (.gt (.var "m") (.int 1)) (by simp [rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_07Rule006LinearPowerTimesLinearOverThreeSqrtsOfLinearReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting_holds_complex : rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)) (.int 0))]
    (by simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting, rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting_holds_real : rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)) (.int 0))]
    (by simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting, rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansion_holds_complex_integer_exponents : rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansion, rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansion_holds_real_integer_exponents : rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansion, rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate]) (by simp)
    rubi01_01_01_07Rule007LinearOverFourSqrtsOfLinearExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction_holds_complex_integer_exponents : rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction])
      have h4 := h (.ne (.var "h") (.int 0)) (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction_holds_real_integer_exponents : rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.var "h")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3))) (.int 0))]
    (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction, rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction])
      have h2 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction])
      have h4 := h (.ne (.var "h") (.int 0)) (by simp [rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_07Rule009LinearPowerTimesQuadraticOverThreeSqrtsOfLinearReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.body rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.result rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "m" = m, env "a" = a, env "p" = p, env "b" = b, env "q" = q,
      env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + (k1 : 𝕜) * p) (r := P.pow x m
      * P.pow x p ^ k1) 1 k1 0 H8 H9
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := q + -1 * p) (r := P.pow x q * (P.pow x p)⁻¹) 1 (-1) 0 H10 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow x p * a + P.pow x q
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a * P.pow x p + b * P.pow x q) (e := (k1 : 𝕜)) (r := (P.pow x p
      * a + P.pow x q * b) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a * P.pow x p + b * P.pow x q = (P.pow x p * a + P.pow x q * b) by ring, ])
  have hx1 : P.pow x p ≠ 0 := (L.pow_ne H9)
  have hn2 : a + b * (P.pow x q * (P.pow x p)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) = ((P.pow x p * a + P.pow x q
        * b)) / (P.pow x p) by (generalize P.pow x q = X3 at *; generalize P.pow x p = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H9))
  have hz1 : P.pow x p ^ (-k1) = (P.pow x p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x q
      * (P.pow x p)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x p * a + P.pow x q * b) ^ k1
      * (P.pow x p ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) = (P.pow x p * a + P.pow x q * b)
          * P.pow x p ^ (-1 : ℤ) by (generalize P.pow x q = X3 at *; generalize P.pow x p = X2 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x p), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp2.1, hp4.1⟩, ?_⟩
  have hx2 : P.pow x p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H9))
  generalize P.pow x m = X1 at *
  generalize P.pow x p = X2 at *
  generalize P.pow x q = X3 at *
  generalize X2 ^ k1 = X4 at *
  generalize (X2 * a + X3 * b) ^ k1 = X5 at *
  field_simp

theorem rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_real : rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := rubi01_01_01_07Version4_16Rule003FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.conditions rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.body rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.result rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "m" = m, env "a" = a, env "p" = p, env "b" = b, env "q" = q,
      env "c" = c, env "r" = r, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, -, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + (k1 : 𝕜) * p) (r := P.pow x m
      * P.pow x p ^ k1) 1 k1 0 H10 H11
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := q + -1 * p) (r := P.pow x q * (P.pow x p)⁻¹) 1 (-1) 0 H12 H11
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := r + -1 * p) (r := P.pow x r * (P.pow x p)⁻¹) 1 (-1) 0 H13 H11
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : P.pow x p * a + P.pow x q * b + P.pow x r
      * c ≠ 0 := fun h => (L.pow.ne_zero _ _ H14) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := a * P.pow x p + b * P.pow x q + c
      * P.pow x r) (e := (k1 : 𝕜)) (r := (P.pow x p * a + P.pow x q * b + P.pow x r
      * c) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (by
      rw [show a * P.pow x p + b * P.pow x q + c * P.pow x r = (P.pow x p * a + P.pow x q
          * b + P.pow x r * c) by ring, ])
  have hx1 : P.pow x p ≠ 0 := (L.pow_ne H11)
  have hn2 : a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r * (P.pow x p)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r * (P.pow x p)⁻¹) = ((P.pow x p
        * a + P.pow x q * b + P.pow x r
        * c)) / (P.pow x p) by (generalize P.pow x r = X4 at *; generalize P.pow x q = X3 at *; generalize P.pow x p = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H11))
  have hz1 : P.pow x p ^ (-k1) = (P.pow x p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H11) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r
      * (P.pow x p)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x p * a + P.pow x q * b + P.pow x r
      * c) ^ k1 * (P.pow x p ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r * (P.pow x p)⁻¹) = (P.pow x p
          * a + P.pow x q * b + P.pow x r * c)
          * P.pow x p ^ (-1 : ℤ) by (generalize P.pow x r = X4 at *; generalize P.pow x q = X3 at *; generalize P.pow x p = X2 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x p), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨hp1.1, ⟨hp2.1, hp3.1⟩, hp5.1⟩, ?_⟩
  have hx2 : P.pow x p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H11))
  generalize P.pow x m = X1 at *
  generalize P.pow x p = X2 at *
  generalize P.pow x q = X3 at *
  generalize P.pow x r = X4 at *
  generalize X2 ^ k1 = X5 at *
  generalize (X2 * a + X3 * b + X4 * c) ^ k1 = X6 at *
  field_simp

theorem rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_real : rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := rubi01_01_01_07Version4_16Rule004FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting.conditions rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting.body rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting.result rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "p" = p, env "b" = b, env "q" = q, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) * p) (r := P.pow x p ^ k1) k1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := q + -1 * p) (r := P.pow x q * (P.pow x p)⁻¹) 1 (-1) 0 H8 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow x p * a + P.pow x q
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a * P.pow x p + b * P.pow x q) (e := (k1 : 𝕜)) (r := (P.pow x p
      * a + P.pow x q * b) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a * P.pow x p + b * P.pow x q = (P.pow x p * a + P.pow x q * b) by ring, ])
  have hx1 : P.pow x p ≠ 0 := (L.pow_ne H7)
  have hn2 : a + b * (P.pow x q * (P.pow x p)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) = ((P.pow x p * a + P.pow x q
        * b)) / (P.pow x p) by (generalize P.pow x q = X2 at *; generalize P.pow x p = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H7))
  have hz1 : P.pow x p ^ (-k1) = (P.pow x p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x q
      * (P.pow x p)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x p * a + P.pow x q * b) ^ k1
      * (P.pow x p ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) = (P.pow x p * a + P.pow x q * b)
          * P.pow x p ^ (-1 : ℤ) by (generalize P.pow x q = X2 at *; generalize P.pow x p = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x p), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp2.1, hp4.1⟩, ?_⟩
  have hx2 : P.pow x p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H7))
  generalize P.pow x p = X1 at *
  generalize P.pow x q = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize (X1 * a + X2 * b) ^ k1 = X4 at *
  field_simp

theorem rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_real : rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting.conditions rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting.body rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting.result rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "p" = p, env "b" = b, env "q" = q, env "c" = c,
      env "r" = r, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) * p) (r := P.pow x p ^ k1) k1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := q + -1 * p) (r := P.pow x q * (P.pow x p)⁻¹) 1 (-1) 0 H10 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := r + -1 * p) (r := P.pow x r * (P.pow x p)⁻¹) 1 (-1) 0 H11 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : P.pow x p * a + P.pow x q * b + P.pow x r
      * c ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := a * P.pow x p + b * P.pow x q + c
      * P.pow x r) (e := (k1 : 𝕜)) (r := (P.pow x p * a + P.pow x q * b + P.pow x r
      * c) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a * P.pow x p + b * P.pow x q + c * P.pow x r = (P.pow x p * a + P.pow x q
          * b + P.pow x r * c) by ring, ])
  have hx1 : P.pow x p ≠ 0 := (L.pow_ne H9)
  have hn2 : a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r * (P.pow x p)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r * (P.pow x p)⁻¹) = ((P.pow x p
        * a + P.pow x q * b + P.pow x r
        * c)) / (P.pow x p) by (generalize P.pow x r = X3 at *; generalize P.pow x q = X2 at *; generalize P.pow x p = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H9))
  have hz1 : P.pow x p ^ (-k1) = (P.pow x p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r
      * (P.pow x p)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x p * a + P.pow x q * b + P.pow x r
      * c) ^ k1 * (P.pow x p ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r * (P.pow x p)⁻¹) = (P.pow x p
          * a + P.pow x q * b + P.pow x r * c)
          * P.pow x p ^ (-1 : ℤ) by (generalize P.pow x r = X3 at *; generalize P.pow x q = X2 at *; generalize P.pow x p = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x p), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨hp1.1, ⟨hp2.1, hp3.1⟩, hp5.1⟩, ?_⟩
  have hx2 : P.pow x p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H9))
  generalize P.pow x p = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x r = X3 at *
  generalize X1 ^ k1 = X4 at *
  generalize (X1 * a + X2 * b + X3 * c) ^ k1 = X5 at *
  field_simp

theorem rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_real : rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction.conditions rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction.body rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction.result rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B, env "c" = c, env "d" = d,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : I.root (c + d
      * x) 2 ≠ 0 := fun h => H9
          (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn2 := L.ne_zero_of_root_ne_zero H6 hn1
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : I.root (e + f
      * x) 2 ≠ 0 := fun h => H9
          (by linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn5 := L.ne_zero_of_root_ne_zero H7 hn4
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : I.root (g + h₀
      * x) 2 ≠ 0 := fun h => H9
          (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn8 := L.ne_zero_of_root_ne_zero H8 hn7
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  refine ⟨⟨⟨⟨H6, H7⟩, H8⟩, H9⟩, ⟨⟨⟨⟨⟨H6, H7⟩, H8⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H5)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H5)⟩, ⟨fun _ => hn3,
      fun _ => hn6⟩, fun _ => hn9⟩, ?_⟩
  have hs1 := L.root_sq _ H6
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H8
  generalize I.root (c + d * x) 2 = X1 at *
  generalize I.root (e + f * x) 2 = X2 at *
  generalize I.root (g + h₀ * x) 2 = X3 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X3 ^ 2 := by linear_combination -hs3
  generalize eD1 : (-(d * x) + X1 ^ 2) + d * x = D1 at *
  generalize eD2 : (-(f * x) + X2 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X3 ^ 2) + h₀ * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex := rubi01_01_01_07Rule001TwoLinearsOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.conditions rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.body rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.result rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero,
    IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "A" = A, env "B" = B, env "c" = c, env "d" = d,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, ⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1.1) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := 3 * 2⁻¹) (r := I.root (c + d * x) 2 * (c + d
      * x)) 1 (L.root_pow _ _ H8 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H5
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H6
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.2) hn7
          (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * (c + d * x) * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * (c + d * x) * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (c + d
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne_zero H8 hn3)) ((L.root_ne_zero H9 hn6)))
        ((L.root_ne_zero H10 hn9))) (hn2)
  have hn11 : b ^ 2 - 4 * a * 0 ≠ 0 := by
    rw [show b ^ 2 - 4 * a * 0 = b ^ 2 by ring]
    exact pow_ne_zero _ H2
  have hn12 : a + b * x ≠ 0 := fun h => E.quadratic a b 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) hn11
          (by linear_combination 1 * h)
  have hn13 : a + b * x ≠ 0 := fun h => hn12 (by linear_combination h)
  have hn14 : I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (a + b * x) 2 * I.root (c + d * x) 2 * I.root (e + f * x) 2
        * I.root (g + h₀ * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn13)) ((L.root_ne_zero H8 hn3)))
        ((L.root_ne_zero H9 hn6))) ((L.root_ne_zero H10 hn9))
  have hn15 : f * h₀ * I.root (c + d * x) 2 ≠ 0 := by
    rw [show f * h₀ * I.root (c + d * x) 2 = f * h₀ * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne_zero H8 hn3))
  refine ⟨⟨⟨H7, ⟨⟨Or.inr hp1.1, H9⟩, H10⟩, hn10⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, H10⟩, hn14⟩, H7, ⟨⟨H8, H9⟩,
      H10⟩, H11⟩, ⟨⟨⟨⟨⟨⟨⟨H7, H9⟩, H10⟩, H8, hn15⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)) (H6)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H5)) (H6)⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H4)) (H5)) (H6)⟩,
      ⟨⟨fun _ => hn13, fun _ => hn6⟩, fun _ => hn9⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + b * x) 2 ≠ 0 := (L.root_ne_zero H7 hn13)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H8 hn3)
  have hx3 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H9 hn6)
  have hx4 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H10 hn9)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H9
  have hs4 := L.root_sq _ H10
  generalize I.root (c + d * x) 2 = X1 at *
  generalize I.root (a + b * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs3
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs4
  generalize eD1 : (-(b * x) + X2 ^ 2) + b * x = D1 at *
  generalize eD2 : (-(f * x) + X3 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : (-(d * x) + X1 ^ 2) + d * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex := rubi01_01_01_07Rule005SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.conditions rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.body rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.result rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "A" = A, env "C" = C, env "c" = c,
      env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H6, ⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * (a + b * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow (a + b
      * x) ((k1 : 𝕜) / 2) * (a + b * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : (k1 : 𝕜) + 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 3 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : d * f * h₀ * (2 * ((k1 : 𝕜) / 2) + 3) ≠ 0 := by
    rw [show d * f * h₀ * (2 * ((k1 : 𝕜) / 2) + 3) = d * f * h₀ * ((k1 : 𝕜) + 3) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H5)) (hn1)
  have hn3 : I.root (c + d
      * x) 2 ≠ 0 := fun h => H10
          (by linear_combination (I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn4 := L.ne_zero_of_root_ne_zero H7 hn3
  have hn5 : c + d * x ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (e + f
      * x) 2 ≠ 0 := fun h => H10
          (by linear_combination (I.root (c + d * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn7 := L.ne_zero_of_root_ne_zero H8 hn6
  have hn8 : e + f * x ≠ 0 := fun h => hn7 (by linear_combination h)
  have hn9 : I.root (g + h₀
      * x) 2 ≠ 0 := fun h => H10
          (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2) * h)
  have hn10 := L.ne_zero_of_root_ne_zero H9 hn9
  have hn11 : g + h₀ * x ≠ 0 := fun h => hn10 (by linear_combination h)
  refine ⟨⟨hp2.1, ⟨⟨H7, H8⟩, H9⟩, H10⟩, ⟨⟨⟨⟨⟨⟨H6, H7⟩, H8⟩, H9⟩, hn2⟩, hn2⟩, ⟨fun _ => hn5,
      fun _ => hn8⟩, fun _ => hn11⟩, ?_⟩
  have hx1 : a + b * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn12 : 2 * ((k1 : 𝕜) / 2) + 3 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  have hs3 := L.root_sq _ H9
  generalize P.pow (a + b * x) ((k1 : 𝕜) / 2) = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs2
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs3
  generalize eD1 : a + b * x = D1 at *
  generalize eD2 : (-(d * x) + X2 ^ 2) + d * x = D2 at *
  generalize eD3 : (-(f * x) + X3 ^ 2) + f * x = D3 at *
  generalize eD4 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D4 at *
  generalize eD5 : 2 * ((k1 : 𝕜) / 2) + 3 = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction_holds_real : rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction_holds_complex : rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex := rubi01_01_01_07Rule010LinearPowerTimesQuadraticBinomialOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction.conditions rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction.body rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction.result rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨⟨H7, H8⟩, H9⟩, H10⟩, H11⟩ := hF
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := 3 * 2⁻¹) (r := I.root (c + d * x) 2 * (c + d
      * x)) 1 (L.root_pow _ _ H8 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H5
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H6
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn7
          (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * (c + d * x) * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * (c + d * x) * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (c + d
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne_zero H8 hn3)) ((L.root_ne_zero H9 hn6)))
        ((L.root_ne_zero H10 hn9))) (hn2)
  have hn11 : b * f * h₀ * I.root (c + d * x) 2 ≠ 0 := by
    rw [show b * f * h₀ * I.root (c + d * x) 2 = b * f * h₀ * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H5)) (H6)) ((L.root_ne_zero H8 hn3))
  have hn12 : I.root (a + b
      * x) 2 ≠ 0 := fun h => H11
          (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn13 := L.ne_zero_of_root_ne_zero H7 hn12
  have hn14 : a + b * x ≠ 0 := fun h => hn13 (by linear_combination h)
  refine ⟨⟨⟨H7, ⟨⟨Or.inr hp1.1, H9⟩, H10⟩, hn10⟩, ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩, H11⟩, ⟨⟨⟨⟨⟨⟨H7, H9⟩, H10⟩,
      H8, hn11⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H5))
          (H6)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)) (H5))
          (H6)⟩, ⟨⟨fun _ => hn14, fun _ => hn6⟩, fun _ => hn9⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H8 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H9 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H10 hn9)
  have hs1 := L.root_sq _ H8
  have hs2 := L.root_sq _ H7
  have hs3 := L.root_sq _ H9
  have hs4 := L.root_sq _ H10
  generalize I.root (c + d * x) 2 = X1 at *
  generalize I.root (a + b * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs3
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs4
  generalize eD1 : (-(b * x) + X2 ^ 2) + b * x = D1 at *
  generalize eD2 : (-(f * x) + X3 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : (-(d * x) + X1 ^ 2) + d * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction_holds_real : rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction_holds_complex : rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction.HoldsForAllExponents .complex := rubi01_01_01_07Rule011QuadraticOverFourSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction.conditions rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction.body rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction.result rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨⟨H6, H7⟩, H8⟩, H9⟩, H10⟩ := hF
  have hn1 : d ^ 2 - 4 * c * 0 ≠ 0 := by
    rw [show d ^ 2 - 4 * c * 0 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  have hn2 : c + d * x ≠ 0 := fun h => E.quadratic c d 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.1.2) hn1
          (by linear_combination 1 * h)
  have hn3 : c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := 3 * 2⁻¹) (r := I.root (c + d * x) 2 * (c + d
      * x)) 1 (L.root_pow _ _ H7 hn3)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hn4 : f ^ 2 - 4 * e * 0 ≠ 0 := by
    rw [show f ^ 2 - 4 * e * 0 = f ^ 2 by ring]
    exact pow_ne_zero _ H4
  have hn5 : e + f * x ≠ 0 := fun h => E.quadratic e f 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.1.2) hn4
          (by linear_combination 1 * h)
  have hn6 : e + f * x ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : h₀ ^ 2 - 4 * g * 0 ≠ 0 := by
    rw [show h₀ ^ 2 - 4 * g * 0 = h₀ ^ 2 by ring]
    exact pow_ne_zero _ H5
  have hn8 : g + h₀ * x ≠ 0 := fun h => E.quadratic g h₀ 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2) hn7
          (by linear_combination 1 * h)
  have hn9 : g + h₀ * x ≠ 0 := fun h => hn8 (by linear_combination h)
  have hn10 : I.root (c + d * x) 2 * (c + d * x) * I.root (e + f * x) 2 * I.root (g + h₀
      * x) 2 ≠ 0 := by
    rw [show I.root (c + d * x) 2 * (c + d * x) * I.root (e + f * x) 2 * I.root (g + h₀
        * x) 2 = I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2 * (c + d
        * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.root_ne_zero H7 hn3)) ((L.root_ne_zero H8 hn6)))
        ((L.root_ne_zero H9 hn9))) (hn2)
  have hn11 : b * f * h₀ * I.root (c + d * x) 2 ≠ 0 := by
    rw [show b * f * h₀ * I.root (c + d * x) 2 = b * f * h₀ * I.root (c + d * x) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H2) (H4)) (H5)) ((L.root_ne_zero H7 hn3))
  have hn12 : I.root (a + b
      * x) 2 ≠ 0 := fun h => H10
          (by linear_combination (I.root (c + d * x) 2 * I.root (e + f * x) 2 * I.root (g + h₀ * x) 2) * h)
  have hn13 := L.ne_zero_of_root_ne_zero H6 hn12
  have hn14 : a + b * x ≠ 0 := fun h => hn13 (by linear_combination h)
  refine ⟨⟨⟨H6, ⟨⟨Or.inr hp1.1, H8⟩, H9⟩, hn10⟩, ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩, H10⟩, ⟨⟨⟨⟨⟨⟨H6, H8⟩, H9⟩,
      H7, hn11⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H4))
          (H5)⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (H4))
          (H5)⟩, ⟨⟨fun _ => hn14, fun _ => hn6⟩, fun _ => hn9⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H7 hn3)
  have hx2 : I.root (e + f * x) 2 ≠ 0 := (L.root_ne_zero H8 hn6)
  have hx3 : I.root (g + h₀ * x) 2 ≠ 0 := (L.root_ne_zero H9 hn9)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H6
  have hs3 := L.root_sq _ H8
  have hs4 := L.root_sq _ H9
  generalize I.root (c + d * x) 2 = X1 at *
  generalize I.root (a + b * x) 2 = X2 at *
  generalize I.root (e + f * x) 2 = X3 at *
  generalize I.root (g + h₀ * x) 2 = X4 at *
  obtain rfl : c = -(d * x) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : e = -(f * x) + X3 ^ 2 := by linear_combination -hs3
  obtain rfl : g = -(h₀ * x) + X4 ^ 2 := by linear_combination -hs4
  generalize eD1 : (-(b * x) + X2 ^ 2) + b * x = D1 at *
  generalize eD2 : (-(f * x) + X3 ^ 2) + f * x = D2 at *
  generalize eD3 : (-(h₀ * x) + X4 ^ 2) + h₀ * x = D3 at *
  generalize eD4 : (-(d * x) + X1 ^ 2) + d * x = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction_holds_real : rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction_holds_complex : rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction.HoldsForAllExponents .complex := rubi01_01_01_07Rule012QuadraticBinomialOverFourSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.conditions rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.body rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.result rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "h" = h, env "A" = A, env "B" = B at *
  obtain ⟨he, b0, B0, d0, f0, h0⟩ := hc
  obtain ⟨ha, ⟨⟨hc, hE⟩, hg⟩, hCeg⟩ := hF
  have neA : a + b * x ≠ 0 := by
    intro hz
    refine E.quadratic a b 0 x ?_ ?_ ?_
    · exact hN.mono fun v hv => by simpa only [zero_mul, add_zero] using hv.1
    · simpa only [mul_zero, sub_zero] using pow_ne_zero 2 b0
    · simpa only [zero_mul, add_zero] using hz
  have ra := L.root_ne_zero ha neA
  have rc : I.root (c + d * x) 2 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hCeg)
  have re : I.root (e + f * x) 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hCeg)
  have rg : I.root (g + h * x) 2 ≠ 0 := right_ne_zero_of_mul hCeg
  have nc := L.ne_zero_of_root_ne_zero hc rc
  have ne := L.ne_zero_of_root_ne_zero hE re
  have ng := L.ne_zero_of_root_ne_zero hg rg
  have H := L.shift (v := a + b * x) (e := 3 * 2⁻¹) (r := (a + b * x) * I.root (a + b * x) 2)
    1 1 (show P.powDefined (a + b * x) (2⁻¹) from L.root_pow _ _ ha neA) rfl
    (by push_cast; field_simp [two_ne_zero]; ring) (by simp only [zpow_one]; rw [L.pow_half _ neA]; exact mul_comm (I.root (a + b * x) 2) (a + b * x))
  simp only [H.2]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨hE, ⟨⟨ha, hc⟩, hg⟩, mul_ne_zero (mul_ne_zero ra rc) rg⟩,
      hc, ⟨⟨Or.inr H.1, hE⟩, hg⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero neA ra) re) rg⟩
  · repeat' apply And.intro
    all_goals first | assumption | (intro; assumption) |
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero d0 f0) h0) ra |
      exact mul_ne_zero (mul_ne_zero two_ne_zero f0) h0 |
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero d0) f0) h0
  · have sa := L.root_sq _ ha
    have sc := L.root_sq _ hc
    have se := L.root_sq _ hE
    have sg := L.root_sq _ hg
    generalize I.root (a + b * x) 2 = w at ra sa ⊢
    generalize I.root (c + d * x) 2 = y at rc sc ⊢
    generalize I.root (e + f * x) 2 = z at re se ⊢
    generalize I.root (g + h * x) 2 = u at rg sg ⊢
    obtain rfl : a = w ^ 2 - b * x := by linear_combination -sa
    obtain rfl : c = y ^ 2 - d * x := by linear_combination -sc
    obtain rfl : e = z ^ 2 - f * x := by linear_combination -se
    obtain rfl : g = u ^ 2 - h * x := by linear_combination -sg
    simp only [sub_add_cancel]
    field_simp [ra, rc, re, rg, d0, f0, h0]
    linear_combination -h * w ^ 4 * he

/-- Instance: all ten coefficients are 1, at `x = 0`. -/
theorem rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_real :
    rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .real :=
  rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real QuadraticRadicandNonzeroLaw.real

/-- Instance: all ten coefficients are 1, at `x = 0`. -/
theorem rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_complex :
    rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction.HoldsForAllExponents .complex :=
  rubi01_01_01_07Rule003SqrtLinearTimesLinearOverThreeSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex QuadraticRadicandNonzeroLaw.complex

end OSR.Rubi
