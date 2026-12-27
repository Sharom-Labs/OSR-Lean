module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules001To003WithPowersOfSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The recurrence at every order for which its written divisors are nonzero. -/
def rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_01Rule003SinPowerReductionNondegenerate with
  id := "integration.rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors"
  conditions := [.ne (.var "d") (.int 0), .ne (.var "n") (.int 0)] }

private theorem rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors.conditions
      rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors.body
      rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors.result rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors, rubi04_01_01_01Rule003SinPowerReductionNondegenerate, rubi04_01_01_01Rule003SinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hg1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (c + d * v))
    hb1m.self_of_nhds (hs.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hg1 hb10
  grind

theorem rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives

theorem rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_01Rule003SinPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives

/-- The recurrence at every order for which its written divisors are nonzero. -/
def rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_01Rule004SinPowerReductionNondegenerate with
  id := "integration.rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors"
  conditions := [.ne (.var "d") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

private theorem rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors.conditions
      rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors.body
      rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors.result rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors, rubi04_01_01_01Rule004SinPowerReductionNondegenerate, rubi04_01_01_01Rule004SinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hg2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine (((hc.mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (c + d * v)) hb1p.self_of_nhds
    (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hg1 hg2 hg3 hb10
  grind

theorem rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives

theorem rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_01Rule004SinPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives

end OSR.Rubi
