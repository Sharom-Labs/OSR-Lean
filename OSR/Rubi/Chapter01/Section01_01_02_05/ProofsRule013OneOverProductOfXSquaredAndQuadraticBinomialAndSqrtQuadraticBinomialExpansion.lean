module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.SlitPlaneFromDefined
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  independent := ["c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9503
  description := "RUBI 1.1.3.5 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:13" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#13"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals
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
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.complex _ ((rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[0]!).2) ((rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.var "c") (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hsl0 : eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval FieldInterpretation.complex (Function.update env "x" v) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval DerivativeLaws.complex "x" env t (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (by first | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast]; done) | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))))
  have hsn0 : ComplexFunctions.sqrt (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hsl0 hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals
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
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[0]!).2) ((rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.int 1) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "c") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [droot, Real.sqrt_eq_zero', rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, h2] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0)) (by simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1]
  · simp [Defined, eval, hm1, hc1]
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, h2]
    simp_all
  · simp [DerivativeLaws.real, droot, Real.sqrt_eq_zero', rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, eval, IsDifferentiable, Expr.varList, hm1, h2]
    simp_all
  · simp [droot, Real.sqrt_eq_zero', rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, Defined, eval, hm1, h2]
    simp_all
  · simp [droot, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, eval, hm1, h2]
    field_simp
    grind

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.xPowerN _root_.OSR.Toolkit.powerOfBinomialInXPowerN _root_.OSR.Toolkit.productOfThreeBinomialPowersPKR
  _root_.OSR.Toolkit.productOfThreeBinomialPowersPQMinusOneR _root_.OSR.Toolkit.productOfBinomialPowersKAndQ _root_.OSR.Toolkit.productOfBinomialPowersPAndQTimesBinomial _root_.OSR.Toolkit.integrandsOfBinomialPowersPAndPPlusOne
  _root_.OSR.Toolkit.quotientDByBPowerQ _root_.OSR.Toolkit.binomialPowerPPlusQTimesBinomialPowerR _root_.OSR.Toolkit.productOfBinomialPowersQAndR _root_.OSR.Toolkit.aPowerP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #13: partial fractions in `x^2`, `a = 0`. -/
theorem rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.body
      rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hc⟩ := hcs
  obtain ⟨hR, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, (x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0) ∧ I.root (e + f * x ^ 2) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h =>
      let h' := mul_ne_zero_iff.1 (K.ne_zero _ _ h)
      ⟨mul_ne_zero_iff.1 h'.1, h'.2⟩
  obtain ⟨⟨hA0, hC0⟩, hR0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨hR, hz.mono fun x h => Or.inl (And.intro h.1.1 h.2)⟩, hR, hz.mono fun x h => Or.inl
    (And.intro h.1.2 h.2)⟩,
    fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (c⁻¹)).add (h2.const_mul (-(d * c⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize I.root (e + f * t ^ 2) 2 = R at hR0 ⊢
  generalize t ^ 2 = T at *
  generalize hzC : c + d * T = Cz at hC0 ⊢
  field_simp
  rw [← hzC]
  ring

theorem rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansion, rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_05Rule013OneOverProductOfXSquaredAndQuadraticBinomialAndSqrtQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents
