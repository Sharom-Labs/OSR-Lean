module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRule018TwoPowersOfLinearInSinTimesLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRule019TwoPowersOfLinearInSinTimesLinearInSinReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The written recurrence extends to arbitrary orders wherever its powers and quotients are defined. -/
def rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.var "B") (.int 0), .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

private theorem rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.body
      rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.result rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨-, he1, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : m + n + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn3 hn4 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn3 hn4 hg1 hb10 hb20
    grind

theorem rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    ⟨TrigAndExpLaws.real.sin, TrigAndExpLaws.real.cos, TrigAndExpLaws.real.sq⟩

theorem rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule018TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    ⟨TrigAndExpLaws.complex.sin, TrigAndExpLaws.complex.cos, TrigAndExpLaws.complex.sq⟩

/-- The written recurrence extends to arbitrary orders wherever its powers and quotients are defined. -/
def rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

private theorem rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.body
      rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.result rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn5, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn3 hn4 hn5 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn3 hn4 hn5 hg1 hb10 hb20
    grind

theorem rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    ⟨TrigAndExpLaws.real.sin, TrigAndExpLaws.real.cos, TrigAndExpLaws.real.sq⟩

theorem rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule019TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    ⟨TrigAndExpLaws.complex.sin, TrigAndExpLaws.complex.cos, TrigAndExpLaws.complex.sq⟩

end OSR.Rubi
