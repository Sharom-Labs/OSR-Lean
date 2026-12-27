module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter06.Section06_01_13.StatedRules001To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Affine weights on quadratic hyperbolic functions with zero residual allowed -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

omit [CharZero 𝕜] in
private theorem quadratic_derivative (a b c t : 𝕜) :
    HasDerivAt (fun x => a + b*x + c*x^2) (b + c*(2*t)) t := by
  convert (((hasDerivAt_id' t).const_mul b).const_add a).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul c) using 1
  · ring

/-- The residual numerator may vanish; only the quadratic divisor must be nonzero. -/
def rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor : CalculusRule := { rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy with
  id := "integration.rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor"
  conditions := [.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)] }

def rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor.heads : List HeadSemantics := []

private theorem rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor.conditions rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor.body
      rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor.result rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor.integrals := by
  intro env hc t hF
  simp [rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor, rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, L.pow.pow_two, L.pow.pow_neg_one, L.fn.sinh_def, L.fn.cosh_def] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  intro Φ hΦ
  refine ⟨Or.inl hc, ?_⟩
  refine ((((L.fn.cosh _).comp t (quadratic_derivative a b c t)).const_mul e).mul_const (c⁻¹ * 2⁻¹) |>.fun_add
    (hΦ.const_mul _)).congr_deriv ?_
  field_simp
  ring

theorem rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor.heads rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor.heads], fun E _ =>
    rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor.heads rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor.heads], fun E _ =>
    rubi06_01_13Rule009LinearTimesSinhOfQuadraticReductionWithQuadraticDivisor_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The residual numerator may vanish; only the quadratic divisor must be nonzero. -/
def rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor : CalculusRule := { rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy with
  id := "integration.rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor"
  conditions := [.ne (.app2 .mul (.int 2) (.var "c")) (.int 0)] }

def rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor.heads : List HeadSemantics := []

private theorem rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor.conditions rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor.body
      rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor.result rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor.integrals := by
  intro env hc t hF
  simp [rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor, rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, L.pow.pow_two, L.pow.pow_neg_one, L.fn.sinh_def, L.fn.cosh_def] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  intro Φ hΦ
  refine ⟨Or.inl hc, ?_⟩
  refine ((((L.fn.sinh _).comp t (quadratic_derivative a b c t)).const_mul e).mul_const (c⁻¹ * 2⁻¹) |>.fun_add
    (hΦ.const_mul _)).congr_deriv ?_
  field_simp
  ring

theorem rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor.heads rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor.heads], fun E _ =>
    rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor.heads rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor.heads], fun E _ =>
    rubi06_01_13Rule010LinearTimesCoshOfQuadraticReductionWithQuadraticDivisor_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
