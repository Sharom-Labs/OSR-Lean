module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedRules001To041
public import OSR.Toolkit.LinearCombinationNear
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearFactorsOfQuadratic
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.QuadraticRadicands
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SlitPlaneFromDefined
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4: proofs (core v2 layout, docs/core-v2.md) -/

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

/-- integration.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansion with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (a+b x+c x^2)^p (d+e x+f x^2)^q:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f"))) (.var "x"))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 11949
  description := "RUBI 1.2.1.5 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (a+b x+c x^2)^p (d+e x+f x^2)^q:16" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (a+b x+c x^2)^p (d+e x+f x^2)^q.m#16"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.conditions rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.body rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.result rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.integrals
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
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.complex _ ((rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.integrals[0]!).2) ((rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hc2 := hcs (.ne (.var "f") (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc2
  have hsl0 : eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval FieldInterpretation.complex (Function.update env "x" v) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval DerivativeLaws.complex "x" env t (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (by first | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast]; done) | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  have hsn0 : ComplexFunctions.sqrt (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hsl0 hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, hc2, FieldInterpretation.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) (env "f" / ((ComplexFunctions.sqrt ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2)))) * env "f" * (env "d" + (env "e" * t) + (env "f" * (t ^ 2))))) * (fsq ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2)))); field_simp; ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05 with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (a+b x+c x^2)^p (d+e x+f x^2)^q:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "x"))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 11913
  description := "RUBI 1.2.1.5 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (a+b x+c x^2)^p (d+e x+f x^2)^q:17" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.5 (a+b x+c x^2)^p (d+e x+f x^2)^q.m#17"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 3000000 in
/-- RUBI rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate: explicit term by the symbolic derivative. -/
theorem rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate_holds_complex_integer_exponents : rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.conditions rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.body rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.result rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.integrals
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
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.complex _ ((rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.integrals[0]!).2) ((rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.integrals[1]!).2) (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at h0
  try casesm* _ ∧ _
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc0
  have hc1 := hcs (.ne (.var "f") (.int 0)) (by simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate])
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, Condition.Holds, Defined, eval, hm1, hm2, h2, hn1, hn3] at hc1
  have hsl0 : eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) ∈ Complex.slitPlane := by
    refine Toolkit.slitPlane_of_eventually_defined (u := fun v => eval FieldInterpretation.complex (Function.update env "x" v) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (hasStrictDerivAt_eval DerivativeLaws.complex "x" env t (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (by first | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast]; done) | (simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] <;> simp_all))) ?_ ?_
    · filter_upwards [hF] with v hv
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hv ⊢
      tauto
    · intro hz hd
      simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hz hd
      first | grind | ((try ring_nf at *); grind) | (simp_all; done) | (simp_all; grind)
  have hnz0 := Complex.slitPlane_ne_zero hsl0
  have hsq0 := fsq (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))
  have hsn0 : ComplexFunctions.sqrt (eval FieldInterpretation.complex (Function.update env "x" t) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) ≠ 0 := (fsqz _).not.mpr hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hsl0 hnz0
  simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, FieldInterpretation.toInt?_cast] at hsq0 hsn0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, derivativeExpr, IsDifferentiable, Expr.varList, hm1, hm2, h2, hm11, hn1, hn3, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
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
  · simp [DerivativeLaws.complex, dln, dtan, dsec, dcsc, dcot, dcsch, dtanh, dsech, fsec, fcsc, fcot, ftanh, fsech, fcsch, fsinh, fcosh, ftan, fsin, fcos, fexp, drootC, drootDC, hiv2, fsq, fsqZ, fsqz, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, eval, derivativeExpr, hm1, hm2, h2, hm11, hn1, hn3, hn21, hn31, hn32, hn10, hn4, hn5, hn6, hn7, hn8, hmm3, hmm4, hmm5, hmm6, hc0, hc1, FieldInterpretation.toInt?_cast]
    try casesm* _ ∧ _
    first
    | (field_simp
       ring1)
    | (linear_combination (norm := skip) (env "f" / ((ComplexFunctions.sqrt ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2)))) * env "f" * (env "d" + (env "f" * (t ^ 2))))) * (fsq ((env "a" + (env "b" * t)) + (env "c" * (t ^ 2)))); field_simp; ring1)
    | (field_simp
       first | grind | (try ring_nf at *); grind)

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one

theorem rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate_holds_real_integer_exponents : rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.conditions rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.body rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.result rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.integrals
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.integrals[0]!).2) ((rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate.integrals[1]!).2) (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc0
  have hc1 := hcs (.ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0)) (by simp [rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc1
  have hc2 := hcs (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc2
  have h0 := hF.self_of_nhds
  simp [rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, FieldInterpretation.real] at h0
  have hp : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by
    apply Toolkit.quadratic_radicand_pos (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, Defined, eval, FieldInterpretation.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate, IsDifferentiable, DerivativeLaws.real, Expr.varList, Defined, eval, FieldInterpretation.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

theorem rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate_holds_real_integer_exponents : rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.conditions rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.body rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.result rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.integrals
  refine SymbolicDerivative.two_integral_expansion_holds_of_pointwise_eq DerivativeLaws.real _ ((rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.integrals[0]!).2) ((rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate.integrals[1]!).2) (.app2 .mul (.var "c") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "f") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at hc0
  have hc1 := hcs (.ne (.var "f") (.int 0)) (by simp [rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  have h0 := hF.self_of_nhds
  simp [rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, FieldInterpretation.real] at h0
  have hp : 0 < env "a" + env "b" * t + env "c" * t ^ 2 := by
    apply Toolkit.quadratic_radicand_pos (by convert hc0 using 1; ring)
    filter_upwards [hF] with x hx
    simp [rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, Defined, eval, FieldInterpretation.real] at hx
    tauto
  repeat' casesm* _ ∧ _
  have hs := Real.sq_sqrt hp.le
  have hs0 := (Real.sqrt_pos.mpr hp).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate, IsDifferentiable, DerivativeLaws.real, Expr.varList, Defined, eval, FieldInterpretation.real]
  all_goals first | tauto | grind (splits := 0) (ematch := 0)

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.5 #19: rewriting as the same integral. -/
theorem rubi01_02_01_04Rule038TwoQuadraticPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule038TwoQuadraticPowersUnevaluated.conditions
      rubi01_02_01_04Rule038TwoQuadraticPowersUnevaluated.body rubi01_02_01_04Rule038TwoQuadraticPowersUnevaluated.result
      rubi01_02_01_04Rule038TwoQuadraticPowersUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_04Rule038TwoQuadraticPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_04Rule038TwoQuadraticPowersUnevaluated_holds_real : rubi01_02_01_04Rule038TwoQuadraticPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_04Rule038TwoQuadraticPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Rule038TwoQuadraticPowersUnevaluated_holds_complex : rubi01_02_01_04Rule038TwoQuadraticPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Rule038TwoQuadraticPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.1.5 #20: rewriting as the same integral. -/
theorem rubi01_02_01_04Rule039QuadraticBinomialPowerTimesQuadraticPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule039QuadraticBinomialPowerTimesQuadraticPowerUnevaluated.conditions
      rubi01_02_01_04Rule039QuadraticBinomialPowerTimesQuadraticPowerUnevaluated.body rubi01_02_01_04Rule039QuadraticBinomialPowerTimesQuadraticPowerUnevaluated.result
      rubi01_02_01_04Rule039QuadraticBinomialPowerTimesQuadraticPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_02_01_04Rule039QuadraticBinomialPowerTimesQuadraticPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_04Rule039QuadraticBinomialPowerTimesQuadraticPowerUnevaluated_holds_real : rubi01_02_01_04Rule039QuadraticBinomialPowerTimesQuadraticPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_04Rule039QuadraticBinomialPowerTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Rule039QuadraticBinomialPowerTimesQuadraticPowerUnevaluated_holds_complex : rubi01_02_01_04Rule039QuadraticBinomialPowerTimesQuadraticPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Rule039QuadraticBinomialPowerTimesQuadraticPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_01_04Rule040TwoPowersOfQuadraticInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_04Rule040TwoPowersOfQuadraticInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_04Rule040TwoPowersOfQuadraticInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_04Rule040TwoPowersOfQuadraticInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_04Rule041PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_04Rule041PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_04Rule041PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_04Rule041PowerOfQuadraticBinomialInLinearTimesPowerOfQuadraticInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansion_holds_complex_integer_exponents : rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate) rfl []
    (by simp [rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansion, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate]) (by simp)
    rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansion_holds_real_integer_exponents : rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate) rfl []
    (by simp [rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansion, rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate]) (by simp)
    rubi01_02_01_04Rule033SqrtQuadraticOverQuadraticExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05_holds_complex_integer_exponents : rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate) rfl []
    (by simp [rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate]) (by simp)
    rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05_holds_real_integer_exponents : rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate) rfl []
    (by simp [rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05, rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate]) (by simp)
    rubi01_02_01_04Rule034SqrtQuadraticOverQuadraticBinomialExpansionCopyFrom01_02_01_05Nondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansion.conditions rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansion.body rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansion.result rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H7, H8⟩ := hF
  have hr1 : a + c * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := c) 1 (f := fun y => a + c * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H2 H3
  have hn2 : I.root (a + c * x ^ 2) 2 * (d + e * x + f * x ^ 2) ≠ 0 := by
    rw [show I.root (a + c * x ^ 2) 2 * (d + e * x + f * x ^ 2) = I.root (a + c * x ^ 2) 2
        * (d + e * x + f * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hr1)) (H8)
  refine ⟨⟨⟨H7, (L.root_ne_zero H7 hr1)⟩, H7, hn2⟩, ⟨H6, H6⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr1)
  have hs1 := L.root_sq _ H7
  generalize I.root (a + c * x ^ 2) 2 = X1 at *
  obtain rfl : a = -(c * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x + f * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansion_holds_real : rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansion.HoldsForAllExponents .real := rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansion_holds_complex : rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansion_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansionCopyFrom01_02_01_05_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansionCopyFrom01_02_01_05.conditions rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansionCopyFrom01_02_01_05.body rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansionCopyFrom01_02_01_05.result rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansionCopyFrom01_02_01_05.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansionCopyFrom01_02_01_05, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H7, H8⟩ := hF
  have hr1 : a + c * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := c) 1 (f := fun y => a + c * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨H, _⟩ := hy
      exact H) (fun y => by ring) H2 H3
  have hn2 : I.root (a + c * x ^ 2) 2 * (d + e * x + f * x ^ 2) ≠ 0 := by
    rw [show I.root (a + c * x ^ 2) 2 * (d + e * x + f * x ^ 2) = I.root (a + c * x ^ 2) 2
        * (d + e * x + f * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero H7 hr1)) (H8)
  refine ⟨⟨⟨H7, (L.root_ne_zero H7 hr1)⟩, H7, hn2⟩, ⟨H6, H6⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H7 hr1)
  have hs1 := L.root_sq _ H7
  generalize I.root (a + c * x ^ 2) 2 = X1 at *
  obtain rfl : a = -(c * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x + f * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansionCopyFrom01_02_01_05_holds_real : rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansionCopyFrom01_02_01_05.HoldsForAllExponents .real := rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansionCopyFrom01_02_01_05_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansionCopyFrom01_02_01_05_holds_complex : rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansionCopyFrom01_02_01_05.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Rule035SqrtQuadraticBinomialOverQuadraticExpansionCopyFrom01_02_01_05_holds_of_laws InterpretationLawsNearPoint.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.conditions rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.body rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.result rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at *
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

theorem rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_off_all_cuts : rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_01_04Rule032OneOverProductOfQuadraticAndSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end


section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the radical formula wherever its discriminant roots and the new affine square roots exist. -/
def rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewriting with
  id := "integration.rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts"
  conditions := rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  offCutComplex := [(.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
    (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x")))]
  description := "Quadratic square-root factors away from their branch cuts" }

def rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = d = e = 1`, `c = f = -1`, near `x = 1/4`. -/
theorem rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts.heads rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have rootD := complex_root_two_defined_iff E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAwayFromBranchCuts, rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewriting, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [L.pow.pow_two, L.pow.pow_neg_one, rootD] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  have hD : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := (rootD _).2 (by assumption)
  have hq := L.root_sq _ hD
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have ha : a ≠ 0 := by assumption
  have bq : b + q ≠ 0 := (quartic_unit_factors ha hc0 hq).2.1
  refine ⟨⟨⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hc0)⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero bq⟩⟩, fun ⟨cut1, cut2⟩ => ?_⟩
  have w1 : I.rootDefined (a + b * t + c * t ^ 2) 2 := (rootD _).2 (by assumption)
  have r1 := L.hasDerivAt_affine_roots_div_quadratic_root_eq_zero (mul_ne_zero two_ne_zero bq) (quadratic_same_discriminant_factor hq) cut1 cut2 w1
  refine ⟨?_, ?_, r1, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *
  all_goals have nz1 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut1), Complex.slitPlane_ne_zero cut1⟩).2.2.2
  all_goals have nz2 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut2), Complex.slitPlane_ne_zero cut2⟩).2.2.2
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact Or.inl (by assumption) | tauto
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact Or.inl (by assumption) | tauto
  · simp only [mul_inv, one_mul]
    generalize I.root (b + q + 2 * c * t) 2 = R1 at nz1 ⊢
    generalize I.root (2 * a + (b + q) * t) 2 = R2 at nz2 ⊢
    generalize I.root (a + b * t + c * t ^ 2) 2 = W1 at *
    generalize I.root (d + e * t + f * t ^ 2) 2 = W2 at *
    field_simp <;> ring


/-- Keep the radical formula wherever its discriminant roots and the new affine square roots exist. -/
def rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting with
  id := "integration.rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts"
  conditions := rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  offCutComplex := [(.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
    (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x")))]
  description := "Quadratic square-root factors away from their branch cuts" }

def rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = f = -1`, near `x = 1/4`. -/
theorem rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have rootD := complex_root_two_defined_iff E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [L.pow.pow_two, L.pow.pow_neg_one, rootD] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at hc hF ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  have hD : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := (rootD _).2 (by assumption)
  have hq := L.root_sq _ hD
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have ha : a ≠ 0 := by assumption
  have bq : b + q ≠ 0 := (quartic_unit_factors ha hc0 hq).2.1
  refine ⟨⟨⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hc0)⟩,
    ⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero bq⟩⟩, fun ⟨cut1, cut2⟩ => ?_⟩
  have w1 : I.rootDefined (a + b * t + c * t ^ 2) 2 := (rootD _).2 (by assumption)
  have r1 := L.hasDerivAt_affine_roots_div_quadratic_root_eq_zero (mul_ne_zero two_ne_zero bq) (quadratic_same_discriminant_factor hq) cut1 cut2 w1
  refine ⟨?_, ?_, r1, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *
  all_goals have nz1 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut1), Complex.slitPlane_ne_zero cut1⟩).2.2.2
  all_goals have nz2 := (L.root_sq_eq_and_root_ne_zero ⟨(rootD _).2 (.inl cut2), Complex.slitPlane_ne_zero cut2⟩).2.2.2
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact Or.inl (by assumption) | tauto
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact Or.inl (by assumption) | tauto
  · simp only [mul_inv, one_mul]
    generalize I.root (b + q + 2 * c * t) 2 = R1 at nz1 ⊢
    generalize I.root (2 * a + (b + q) * t) 2 = R2 at nz2 ⊢
    generalize I.root (a + b * t + c * t ^ 2) 2 = W1 at *
    generalize I.root (d + f * t ^ 2) 2 = W2 at *
    field_simp <;> ring

end

end OSR.Rubi
