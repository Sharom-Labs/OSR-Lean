module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_01.ProofsRule012PowerOfLinearInSinTimesQuadraticInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_04_01.ProofsRule013PowerOfLinearInSinTimesQuadraticBinomialInSinReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- A quadratic-weight recurrence restricted only by its identity, divisors and nonzero primitive coefficient. -/
def rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionNondegenerate with
  id := "integration.rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "B")))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0), .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.conditions
      rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.body
      rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.result rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors, rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionNondegenerate, rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, hn1, hn2, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  clear hn1 hn2 hn3 hn4 hb10
  grind

theorem rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives

theorem rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives

/-- A quadratic-weight recurrence restricted only by its identity, divisors and nonzero primitive coefficient. -/
def rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate with
  id := "integration.rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "A") (.pow (.var "b") (.int 2))) (.app2 .mul (.pow (.var "a") (.int 2)) (.var "C"))) (.int 0), .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.conditions
      rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.body
      rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.result rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors, rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionNondegenerate, rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, hn1, hn2, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  clear hn1 hn2 hn3 hn4 hb10
  grind

theorem rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives

theorem rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives

end OSR.Rubi
