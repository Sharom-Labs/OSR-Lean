module

public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To058
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.SymDeriv
import OSR.Toolkit.Algebraic
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearFactorsOfQuadratic
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.QuadraticRootQuotient
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.TrinomialProducts
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

/-- integration.rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f"))) (.int 0),
    .ne (.app2 .mul (.int 2) (.var "f")) (.int 0)]
  priority := 11914
  description := "RUBI 1.2.1.6 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:26" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#26"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.conditions rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.body rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.result rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals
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
  refine two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.complex _ ((rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[0]!).2) ((rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (.app2 .mul (.var "h") (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.eq (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hc3 := hcs (.ne (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc3
  have hc4 := hcs (.ne (.app2 .mul (.int 2) (.var "f")) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       grind)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "e")))) (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "h") (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "e"))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 11980
  description := "RUBI 1.2.1.6 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:29" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#29"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.conditions rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.body rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.result rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals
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
  refine two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.complex _ ((rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[0]!).2) ((rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "e")))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "h") (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hc3 := hcs (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "e"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc3
  have hc4 := hcs (.ne (.var "e") (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, hc3, hc4, FieldInterpretation.toInt?_cast]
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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06 with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.var "b")) (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.int (-2))) (.var "g")) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "p")) (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.int (-2))) (.var "g")) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.var "x"))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "h") (.var "p")) (.int (-1))) (.var "b")) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.int (-2))) (.var "g")) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.pow (.var "x") (.int 2))))))]
  independent := ["a", "b", "c", "d", "f", "g", "h", "q", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)]
  priority := 12128
  description := "RUBI 1.2.1.6 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:24" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q.m#24"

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.conditions rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body
    rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals
  intro env hc t hF
  have ivln2 : intValue? (-2 : ℝ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, ivln2,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn2 : (env "p" + env "q") + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, ivln2,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "p" + env "q") + 1 ≠ 0 := by
    have h := hc3
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h
  have hb1 : 0 < m := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → (env "d" + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkk, emmm1, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one,
        Toolkit.intValue_real_two] at h hn0 hn2 hn3_1 hn3_2 ⊢
    try tauto
  · simp only [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m -
        1) * ((env "d" + (env "f" * (t) ^ 2))) ^ (k)) *
        ((((((env "h" * env "p") * env "b") * env "d") +
        ((((env "a" * (-2)) * env "g") * env "f") * ((env "p" + env "q") + 1))) +
        (((((2 * env "h") * env "p") * ((env "c" * env "d") + (((-1) * env "a") * env "f"))) +
        ((((env "b" * (-2)) * env "g") * env "f") * ((env "p" + env "q") + 1))) * t)) +
        ((((((env "h" * env "p") * (-1)) * env "b") * env "f") +
        ((((env "c" * (-2)) * env "g") * env "f") * ((env "p" + env "q") + 1))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkk, emmm1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result) =
            fun w => (((env "h" * (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (m)) *
            ((env "d" + (env "f" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) +
            ((-1) * (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body =
        ((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m) *
        ((env "d" + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "d" + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "h")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn2c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn2
    have hn3_2c : (((m : ℤ) : ℝ) + ((k : ℤ) : ℝ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3_2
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
        have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "d" + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "d" + (env "f" * (t) ^ 2))) ^ k =
            ((env "d" + (env "f" * (t) ^ 2))) ^ (k - 1) * ((env "d" + (env "f" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "d" + (env "f" * (t) ^ 2))) ^ (k + 1) =
            ((env "d" + (env "f" * (t) ^ 2))) ^ (k - 1) * ((env "d" + (env "f" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "d" + (env "f" * (t) ^ 2))) ^ (k + 2) =
            ((env "d" + (env "f" * (t) ^ 2))) ^ (k - 1) * ((env "d" + (env "f" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize ((env "d" + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
        have hqm1a : (1 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℝ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℝ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℝ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℝ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_complex_integer_exponents : rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.conditions rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body
    rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals
  intro env hc t hF
  have ivln2 : intValue? (-2 : ℂ) = some (-2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, ivln2,
        ivl4] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn2 : (env "p" + env "q") + 1 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, ivln2,
        ivl4] using hc (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hc3 :=
      hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
  have hn3_1 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc3
  have hn3_2 : (env "p" + env "q") + 1 ≠ 0 := by
    have h := hc3
    simp [Condition.Holds, Defined, eval] at h
    tauto
  rcases hkm : intValue? (env "p") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  rcases hkk : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h
  have hb1 : 0 < m := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : (0 : ℝ) < ((m : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "p" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "p" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "p" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "p" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "q" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "q" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body →
      (m < 0 → ((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2)) ≠ 0) ∧
          (k < 0 → (env "d" + (env "f" * (w) ^ 2)) ≠ 0) := by
    intro w h
    simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkk, emmm1, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1, Toolkit.intValue_complex_neg_one,
        Toolkit.intValue_complex_two] at h hn0 hn2 hn3_1 hn3_2 ⊢
    try tauto
  · simp only [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m -
        1) * ((env "d" + (env "f" * (t) ^ 2))) ^ (k)) *
        ((((((env "h" * env "p") * env "b") * env "d") +
        ((((env "a" * (-2)) * env "g") * env "f") * ((env "p" + env "q") + 1))) +
        (((((2 * env "h") * env "p") * ((env "c" * env "d") + (((-1) * env "a") * env "f"))) +
        ((((env "b" * (-2)) * env "g") * env "f") * ((env "p" + env "q") + 1))) * t)) +
        ((((((env "h" * env "p") * (-1)) * env "b") * env "f") +
        ((((env "c" * (-2)) * env "g") * env "f") * ((env "p" + env "q") + 1))) * (t) ^ 2))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkk, emmm1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result) =
            fun w => (((env "h" * (((env "a" + (env "b" * w)) + (env "c" * (w) ^ 2))) ^ (m)) *
            ((env "d" + (env "f" * (w) ^ 2))) ^ (k + 1)) *
            (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) +
            ((-1) * (((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body =
        ((((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m) *
        ((env "d" + (env "f" * (t) ^ 2))) ^ (k)) * (env "g" + (env "h" * t)) := by
      simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) → (env "d" + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine (((((hasDerivAt_const t (env "h")).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul (hasDerivAt_id' t))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 2))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) ((hasDerivAt_const t (env "d")).add ((hasDerivAt_const t (env "f")).mul ((hasDerivAt_id' t).pow 2))))).mul (hasDerivAt_const t ((((2 * env "f") * ((env "p" + env "q") + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn2c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn2
    have hn3_2c : (((m : ℤ) : ℂ) + ((k : ℤ) : ℂ)) + 1 ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn3_2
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
        have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        have hqm1a : (1 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 1 + m ≠ 0 by omega)
        have hqm1b : (((m : ℤ) : ℂ) + 1) ≠ 0 := by exact_mod_cast (show m + 1 ≠ 0 by omega)
        have hqm2a : (2 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 2 + m ≠ 0 by omega)
        have hqm2b : (((m : ℤ) : ℂ) + 2) ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
        have hqm3a : (3 + ((m : ℤ) : ℂ)) ≠ 0 := by exact_mod_cast (show 3 + m ≠ 0 by omega)
        have hqm3b : (((m : ℤ) : ℂ) + 3) ≠ 0 := by exact_mod_cast (show m + 3 ≠ 0 by omega)
        field_simp
        ring
      · have hdmm : ((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ m =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 1) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m + 2) =
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) *
            (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "d" + (env "f" * (t) ^ 2)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : ((env "d" + (env "f" * (t) ^ 2))) ^ k =
            ((env "d" + (env "f" * (t) ^ 2))) ^ (k - 1) * ((env "d" + (env "f" * (t) ^ 2))) ^ 1 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "f" * (t) ^ 2))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : ((env "d" + (env "f" * (t) ^ 2))) ^ (k + 1) =
            ((env "d" + (env "f" * (t) ^ 2))) ^ (k - 1) * ((env "d" + (env "f" * (t) ^ 2))) ^ 2 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "f" * (t) ^ 2))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : ((env "d" + (env "f" * (t) ^ 2))) ^ (k + 2) =
            ((env "d" + (env "f" * (t) ^ 2))) ^ (k - 1) * ((env "d" + (env "f" * (t) ^ 2))) ^ 3 :=
            by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" + (env "f" * (t) ^ 2))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize (((env "a" + (env "b" * t)) + (env "c" * (t) ^ 2))) ^ (m - 1) = Pm
        generalize ((env "d" + (env "f" * (t) ^ 2))) ^ (k - 1) = Pk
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
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.conditions rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.body rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.result rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals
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
  refine two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[0]!).2) ((rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f")))) (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (.app2 .mul (.var "h") (.pow (.app2 .mul (.int 2) (.var "f")) (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, Real.sqrt_eq_zero', rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, hm1, h2] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc1
  have hc2 := hcs (.eq (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  have hc3 := hcs (.ne (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc3
  have hc4 := hcs (.ne (.app2 .mul (.int 2) (.var "f")) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc4]
  · simp [Defined, eval, hm1, hc4]
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, hm1, h2]
    simp_all
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, hm1, h2]
    simp_all
  · simp [droot, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, eval, hm1, h2]
    field_simp
    ring1

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.conditions rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.body rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.result rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals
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
  refine two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[0]!).2) ((rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "e")))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.var "h") (.pow (.var "e") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, Real.sqrt_eq_zero', rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, hm1, h2] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, h2] at hc1
  have hc2 := hcs (.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0)) (by simp [rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  have hc3 := hcs (.ne (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "h")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.var "e"))) (.int 0)) (by simp [rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc3
  have hc4 := hcs (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc4
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc4]
  · simp [Defined, eval, hm1, hc4]
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, hm1, h2]
    simp_all
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, Defined, eval, hm1, h2]
    simp_all
  · simp [droot, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, eval, hm1, h2]
    field_simp
    ring1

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

omit [CharZero 𝕜] in
/-- 1.2.1.5 #41: splitting into two integrals. -/
theorem rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion.conditions
      rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion.body rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion.result
      rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x + c * x ^ 2 = 0 ∨ P.powDefined (a + b * x + c * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + e * x + f * x ^ 2 = 0 ∨ P.powDefined (d + e * x + f * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba h1 h2
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hz3 : d + e * t + f * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : e ^ 2 + -(4 * d * f) = w2 at *
  generalize hw3 : c ^ 2 * d ^ 2 + -(b * c * d * e) + a * c * e ^ 2 + b ^ 2 * d * f +
    -(2 * a * c * d * f) + -(a * b * e * f) + a ^ 2 * f ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz3
  grind

theorem rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion_holds_real : rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion_holds_complex : rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule035LinearOverTwoQuadraticsExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.5 #42: splitting into two integrals. -/
theorem rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion.conditions
      rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion.body rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion.result
      rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env
    "h" = h at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn1, hn2⟩ := hcs
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x + c * x ^ 2 = 0 ∨ P.powDefined (a + b * x + c * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d + f * x ^ 2 = 0 ∨ P.powDefined (d + f * x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba h1 h2
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hz3 : d + f * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c ^ 2 * d ^ 2 + b ^ 2 * d * f + -(2 * a * c * d * f) + a ^ 2 * f ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_real : rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_complex : rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule036LinearOverProductOfQuadraticAndQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #33: rewriting as the same integral. -/
theorem rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated.conditions
      rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated.body rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated.result
      rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated_holds_real : rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated_holds_complex : rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule055TwoQuadraticPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.6 #34: rewriting as the same integral. -/
theorem rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.conditions
      rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.body rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.result
      rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_real : rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_complex : rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule056QuadraticBinomialPowerTimesQuadraticPowerTimesLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #24: lowering the exponent of `a + b x + c x^2` and raising that of `d + f x^2`. -/
theorem rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.conditions
      rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.body
      rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.result rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hf, hpq⟩ := hcs
  obtain ⟨hA, hD⟩ := hF
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  convert (((Toolkit.hasDerivAt_pow_quadratic K hA.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hDi.self_of_nhds)).const_mul (h * (2 * f * (p + q + 1))⁻¹)).add
    (h1.const_mul (-(2 * f * (p + q + 1))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one q hD0]
  generalize P.pow (a + b * t + c * t ^ 2) p = U, P.pow (d + f * t ^ 2) q = W
  generalize hzA : a + b * t + c * t ^ 2 = Az at hA0 ⊢
  generalize hzD : d + f * t ^ 2 = Dz at hD0 ⊢
  field_simp
  rw [← hzA, ← hzD]
  ring

theorem rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_real : rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_complex : rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- #26: `g + h x` is split along `e + 2 f x`. -/
theorem rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.conditions
      rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.body
      rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.result rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, hf⟩ := hcs
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hf, ?_⟩⟩
  convert (h1.const_mul ((2 * g * f + -(h * e)) * (2 * f)⁻¹)).add (h2.const_mul (h * (2 * f)⁻¹))
    using 1
  field_simp
  ring

theorem rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_real : rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_complex : rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #29: `g + h x` is split along `2 d + e x`. -/
theorem rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.conditions
      rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.body
      rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.result rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, -, he⟩ := hcs
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl he, ?_⟩⟩
  convert (h1.const_mul ((g * e + -(2 * h * d)) * e⁻¹)).add (h2.const_mul (h * e⁻¹)) using 1
  field_simp
  ring

theorem rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_real : rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_complex : rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_01_05Rule057LinearPowerTimesTwoPowersOfQuadraticInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_05Rule057LinearPowerTimesTwoPowersOfQuadraticInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_05Rule057LinearPowerTimesTwoPowersOfQuadraticInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_05Rule057LinearPowerTimesTwoPowersOfQuadraticInLinearSubstitution .complex :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_05Rule058LinearPowerTimesPowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_05Rule058LinearPowerTimesPowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_05Rule058LinearPowerTimesPowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_05Rule058LinearPowerTimesPowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution .complex :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.conditions rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.body rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.result rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hc0, hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  have hs1 := L.root_sq _ hr
  generalize I.root (d + e * x + f * x ^ 2) 2 = s at *
  generalize hqv : I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have hf : (b + -1 * q + 2 * c * x) * (b + q + 2 * c * x) = 4 * c * (a + b * x + c * x ^ 2) := by
    linear_combination -hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero (mul_ne_zero (by norm_num) hc0) hp)
  have hd1 := mul_ne_zero hf1 hs
  have hd2 := mul_ne_zero hf2 hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hv : a + b * x + c * x ^ 2 = (4 * c)⁻¹ * ((b + -1 * q + 2 * c * x) *
      (b + q + 2 * c * x)) := by
    rw [hf]; field_simp
  rw [hv]
  clear hf hv hs1 h1 h2 hp hd1 hd2 hqv hr
  generalize e1 : b + -1 * q + 2 * c * x = D1 at *
  generalize e2 : b + q + 2 * c * x = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_complex : rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .complex := rubi01_02_01_05Rule045LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.conditions rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.body rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.result rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  obtain ⟨hc0, hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  have hs1 := L.root_sq _ hr
  generalize I.root (d + f * x ^ 2) 2 = s at *
  generalize hqv : I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have hf : (b + -1 * q + 2 * c * x) * (b + q + 2 * c * x) = 4 * c * (a + b * x + c * x ^ 2) := by
    linear_combination -hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero (mul_ne_zero (by norm_num) hc0) hp)
  have hd1 := mul_ne_zero hf1 hs
  have hd2 := mul_ne_zero hf2 hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hv : a + b * x + c * x ^ 2 = (4 * c)⁻¹ * ((b + -1 * q + 2 * c * x) *
      (b + q + 2 * c * x)) := by
    rw [hf]; field_simp
  rw [hv]
  clear hf hv hs1 h1 h2 hp hd1 hd2 hqv hr
  generalize e1 : b + -1 * q + 2 * c * x = D1 at *
  generalize e2 : b + q + 2 * c * x = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_01_05Rule047LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.conditions rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.body rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.result rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h2q := mul_ne_zero two_ne_zero hq
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.root (d + e * x + f * x ^ 2) 2 = s at *
  generalize I.root ((c * d + -1 * a * f) ^ 2 + -1 * (b * d + -1 * a * e) * (c * e + -1 * b * f)) 2 = q at *
  clear h2q
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  field_simp
  ring

theorem rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_complex : rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .complex := rubi01_02_01_05Rule048LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.conditions rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.body rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.result rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h2q := mul_ne_zero two_ne_zero hq
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.root (d + e * x + f * x ^ 2) 2 = s at *
  generalize I.root ((c * d + -1 * a * f) ^ 2 + a * c * e ^ 2) 2 = q at *
  clear h2q
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  field_simp
  ring

theorem rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_complex : rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsForAllExponents .complex := rubi01_02_01_05Rule049LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.conditions rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.body rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.result rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
  obtain ⟨hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have h2q := mul_ne_zero two_ne_zero hq
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.root (d + f * x ^ 2) 2 = s at *
  generalize I.root ((c * d + -1 * a * f) ^ 2 + b ^ 2 * d * f) 2 = q at *
  clear h2q
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  field_simp
  ring

theorem rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_01_05Rule050LinearOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.conditions rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.body rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.result rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hr, hq⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  have hs1 := L.root_sq _ hr
  generalize I.root (d + e * x + f * x ^ 2) 2 = s at *
  generalize hqv : I.root (-1 * a * c) 2 = q at *
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq (by rw [hs1, mul_zero])
  have hf : (-1 * q + c * x) * (q + c * x) = c * (a + c * x ^ 2) := by linear_combination -hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero hc0 hp)
  have hd1 := mul_ne_zero hf1 hs
  have hd2 := mul_ne_zero hf2 hs
  have h2q := mul_ne_zero two_ne_zero hq
  refine ⟨by tauto, by tauto, ?_⟩
  have hv : a + c * x ^ 2 = c⁻¹ * ((-1 * q + c * x) * (q + c * x)) := by rw [hf]; field_simp
  rw [hv]
  clear hf hv hs1 h1 h2 hp hd1 hd2 hqv hr h2q
  generalize e1 : -1 * q + c * x = D1 at *
  generalize e2 : q + c * x = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_complex : rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion.HoldsForAllExponents .complex := rubi01_02_01_05Rule046LinearOverProductOfQuadraticBinomialAndSqrtQuadraticExpansion_holds_of_laws InterpretationLaws.complex

end


section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the radical formula wherever its discriminant roots and the new affine square roots exist. -/
def rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting with
  id := "integration.rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts"
  conditions := rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)), .defined (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))]
  offCutComplex := [(.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
    (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x"))),
    (.app2 .add (.app2 .add (.var "e") (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))),
    (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))) (.var "x")))]
  description := "Quadratic square-root factors away from their branch cuts" }

def rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = d = e = g = h = 1`, `c = f = -1`, near `x = 1/4`. -/
theorem rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts.heads rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have rootD := complex_root_two_defined_iff E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts, rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [L.pow.pow_two, L.pow.pow_neg_one, rootD] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  have hD : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := (rootD _).2 (by assumption)
  have hq := L.root_sq _ hD
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have ha : a ≠ 0 := by assumption
  have bq : b + q ≠ 0 := (quartic_unit_factors ha hc0 hq).2.1
  have hf0 : f ≠ 0 := by assumption
  have hd0 : d ≠ 0 := by assumption
  have hD2 : I.rootDefined (e ^ 2 + -1 * 4 * d * f) 2 := (rootD _).2 (by assumption)
  have hs := L.root_sq _ hD2
  generalize I.root (e ^ 2 + -1 * 4 * d * f) 2 = s at *
  have es : e + s ≠ 0 := (quartic_unit_factors hd0 hf0 hs).2.1
  refine ⟨⟨⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hc0)⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero bq⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hf0)⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero es⟩⟩, fun ⟨cut1, cut2, cut3, cut4⟩ => ?_⟩
  have w1 : I.rootDefined (a + b * t + c * t ^ 2) 2 := (rootD _).2 (by assumption)
  have r1 := L.hasDerivAt_affine_roots_div_quadratic_root_eq_zero (mul_ne_zero two_ne_zero bq) (quadratic_same_discriminant_factor hq) cut1 cut2 w1
  have w2 : I.rootDefined (d + e * t + f * t ^ 2) 2 := (rootD _).2 (by assumption)
  have r2 := L.hasDerivAt_affine_roots_div_quadratic_root_eq_zero (mul_ne_zero two_ne_zero es) (quadratic_same_discriminant_factor hs) cut3 cut4 w2
  have dr := r1.fun_mul r2
  simp only [zero_mul, mul_zero, add_zero] at dr
  refine ⟨?_, ?_, dr.congr_of_eventuallyEq (.of_forall fun x => ?_), ?_⟩
  rotate_left 2
  · simp only [mul_inv]; ring
  rotate_right 1
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *
  all_goals casesm* _ ∧ _
  all_goals have nz1 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut1), Complex.slitPlane_ne_zero cut1⟩).2.2.2
  all_goals have nz2 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut2), Complex.slitPlane_ne_zero cut2⟩).2.2.2
  all_goals have nz3 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut3), Complex.slitPlane_ne_zero cut3⟩).2.2.2
  all_goals have nz4 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut4), Complex.slitPlane_ne_zero cut4⟩).2.2.2
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact Or.inl (by assumption)
  · simp only [mul_inv, one_mul]
    generalize I.root (b + q + 2 * c * t) 2 = R1 at nz1 ⊢
    generalize I.root (2 * a + (b + q) * t) 2 = R2 at nz2 ⊢
    generalize I.root (a + b * t + c * t ^ 2) 2 = W1 at *
    generalize I.root (e + s + 2 * f * t) 2 = R3 at nz3 ⊢
    generalize I.root (2 * d + (e + s) * t) 2 = R4 at nz4 ⊢
    generalize I.root (d + e * t + f * t ^ 2) 2 = W2 at *
    field_simp <;> ring
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact Or.inl (by assumption)


/-- Keep the radical formula wherever its discriminant roots and the new affine square roots exist. -/
def rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting with
  id := "integration.rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts"
  conditions := rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)), .defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2))]
  offCutComplex := [(.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
    (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x"))),
    (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2)) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))),
    (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2)) (.var "x")))]
  description := "Quadratic square-root factors away from their branch cuts" }

def rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = d = g = h = 1`, `c = f = -1`, near `x = 1/4`. -/
theorem rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have rootD := complex_root_two_defined_iff E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [L.pow.pow_two, L.pow.pow_neg_one, rootD] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at hc hF ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  have hD : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := (rootD _).2 (by assumption)
  have hq := L.root_sq _ hD
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have ha : a ≠ 0 := by assumption
  have bq : b + q ≠ 0 := (quartic_unit_factors ha hc0 hq).2.1
  have hf0 : f ≠ 0 := by assumption
  have hd0 : d ≠ 0 := by assumption
  have hD2 : I.rootDefined (-4 * d * f) 2 := (rootD _).2 (by assumption)
  have hs := L.root_sq _ hD2
  generalize I.root (-4 * d * f) 2 = s at *
  have hs0 : s ^ 2 = (0 : ℂ) ^ 2 + -1 * 4 * d * f := by linear_combination hs
  have es : s ≠ 0 := by simpa using (quartic_unit_factors hd0 hf0 hs0).2.1
  refine ⟨⟨⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hc0)⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero bq⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hf0)⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero es⟩⟩, fun ⟨cut1, cut2, cut3, cut4⟩ => ?_⟩
  have w1 : I.rootDefined (a + b * t + c * t ^ 2) 2 := (rootD _).2 (by assumption)
  have r1 := L.hasDerivAt_affine_roots_div_quadratic_root_eq_zero (mul_ne_zero two_ne_zero bq) (quadratic_same_discriminant_factor hq) cut1 cut2 w1
  have w2 : I.rootDefined (d + f * t ^ 2) 2 := (rootD _).2 (by assumption)
  have w2' : I.rootDefined (d + 0 * t + f * t ^ 2) 2 := by simpa only [zero_mul, add_zero] using w2
  have r2 := L.hasDerivAt_affine_roots_div_quadratic_root_eq_zero (a := d) (b := 0) (c := f)
    (A := s) (B := 2 * f) (C := 2 * d) (D := s) (mul_ne_zero two_ne_zero es)
    (fun x => by simpa only [zero_add] using quadratic_same_discriminant_factor hs0 x) cut3 cut4 w2'
  simp only [zero_mul, add_zero] at r2
  have dr := r1.fun_mul r2
  simp only [zero_mul, mul_zero, add_zero] at dr
  refine ⟨?_, ?_, dr.congr_of_eventuallyEq (.of_forall fun x => ?_), ?_⟩
  rotate_left 2
  · simp only [mul_inv]; ring
  rotate_right 1
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *
  all_goals casesm* _ ∧ _
  all_goals have nz1 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut1), Complex.slitPlane_ne_zero cut1⟩).2.2.2
  all_goals have nz2 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut2), Complex.slitPlane_ne_zero cut2⟩).2.2.2
  all_goals have nz3 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut3), Complex.slitPlane_ne_zero cut3⟩).2.2.2
  all_goals have nz4 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut4), Complex.slitPlane_ne_zero cut4⟩).2.2.2
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact Or.inl (by assumption)
  · simp only [mul_inv, one_mul]
    generalize I.root (b + q + 2 * c * t) 2 = R1 at nz1 ⊢
    generalize I.root (2 * a + (b + q) * t) 2 = R2 at nz2 ⊢
    generalize I.root (a + b * t + c * t ^ 2) 2 = W1 at *
    generalize I.root (s + 2 * f * t) 2 = R3 at nz3 ⊢
    generalize I.root (2 * d + (s) * t) 2 = R4 at nz4 ⊢
    generalize I.root (d + f * t ^ 2) 2 = W2 at *
    field_simp <;> ring
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact Or.inl (by assumption)

end


section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the printed cube-root ratio where its new bases are off the cut. -/
def rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting with
  id := "integration.rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts"
  conditions := rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting.conditions ++ [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1)))) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))]
  description := "Quadratic cube-root rewriting away from the new cuts" }

def rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = 2/9`, `b = c = e = f = h = 1`, `d = 1/3`, `g = 0`, near `x = I`. -/
theorem rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts.heads rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAwayFromBranchCuts, rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [L.pow.pow_two, L.pow.pow_neg_one, complex_root_two_defined_iff E, one_mul, inv_three_int_or_iff] at hc hF ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  have hD : b ^ 2 + -1 * 4 * a * c ≠ 0 := by assumption
  generalize hk : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ = k at *
  have hk0 : k ≠ 0 := hk ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hc0) (inv_ne_zero hD)
  have fa (v : ℂ) : k * a + b * k * v + c * k * v ^ 2 = k * (a + b * v + c * v ^ 2) := by ring
  simp only [fa]
  refine ⟨⟨.of_forall (fun _ => by tauto),
    (hasNonzeroDerivativeNear_of_quadratic (t := t) (a := a) (b := b) hc0 (fun _ => rfl)).const_mul hk0⟩, fun cut => ?_⟩
  have pw : P.powDefined (a + b * t + c * t ^ 2) 3⁻¹ := by assumption
  have pk : P.powDefined (k * (a + b * t + c * t ^ 2)) 3⁻¹ := .inl cut
  refine ⟨?_, ?_, L.hasDerivAt_scaled_power_div_power_eq_zero hk0 (hasDerivAt_quadratic_polynomial a b c t) pw pk, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *
  all_goals have nk := L.alg.ne_zero _ _ pk
  · repeat' apply And.intro
    all_goals first | assumption | trivial | tauto
  · repeat' apply And.intro
    all_goals first | assumption | trivial | tauto
  · simp only [mul_inv]
    generalize P.pow (k * (a + b * t + c * t ^ 2)) 3⁻¹ = V at nk ⊢
    generalize P.pow (a + b * t + c * t ^ 2) 3⁻¹ = W at *
    generalize d + e * t + f * t ^ 2 = J at *
    field_simp <;> ring

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06_holds_complex_integer_exponents : rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06, rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06_holds_complex : rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06, rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06_holds_real : rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06, rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06_holds_real_integer_exponents : rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06, rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      have h1 := h (.ne (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)) (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      have h2 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      have h3 := h (.ne (.var "q") (.int 0)) (by simp [rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule034QuadraticPowerTimesQuadraticBinomialPowerTimesLinearReductionCopyFrom01_02_01_06Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_complex_integer_exponents : rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "f")) (.int 0))]
    (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_complex : rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "f")) (.int 0))]
    (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "f")) (.int 0))]
    (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_real_integer_exponents : rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "f")) (.int 0))]
    (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion, rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      have h2 := h (.ne (.app2 .add (.app2 .mul (.var "h") (.var "e")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "g")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      have h3 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_05Rule038LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_complex_integer_exponents : rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate]) (by simp)
    rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_complex : rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate]) (by simp)
    rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_real : rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate]) (by simp)
    rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion_holds_real_integer_exponents : rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate) rfl []
    (by simp [rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansion, rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate]) (by simp)
    rubi01_02_01_05Rule041LinearOverProductOfQuadraticAndSqrtQuadraticExpansionNondegenerate_holds_real_integer_exponents
