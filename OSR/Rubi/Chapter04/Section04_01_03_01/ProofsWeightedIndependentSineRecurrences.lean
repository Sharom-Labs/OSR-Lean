module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRules024To025OfTwoPowersOfLinearInSinAndLinearInSinByReduction
public import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsRules033To034WithPowersOfLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The written recurrence extends to arbitrary orders wherever its powers and quotients are defined. -/
def rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate with
  id := "integration.rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

private theorem rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors.conditions
      rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors.body
      rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors.result rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors, rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn7, hn4, hd, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hn5 : d ^ 2 ≠ 0 := pow_ne_zero _ hd
  have hg1 : ¬d = 0 := hd
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (c + d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : c + d * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1
  clear hn4 hn5 hn6 hn7 hg1 hb10
  grind

theorem rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    ⟨TrigAndExpLaws.real.sin, TrigAndExpLaws.real.cos, TrigAndExpLaws.real.sq⟩

theorem rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule023SquareOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    ⟨TrigAndExpLaws.complex.sin, TrigAndExpLaws.complex.cos, TrigAndExpLaws.complex.sq⟩

/-- The written recurrence extends to arbitrary orders wherever its powers and quotients are defined. -/
def rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

private theorem rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.body
      rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.result rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn7, hn4, hn5, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1m.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  clear hn4 hn5 hn6 hn7 hb10 hb20
  grind

theorem rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    ⟨TrigAndExpLaws.real.sin, TrigAndExpLaws.real.cos, TrigAndExpLaws.real.sq⟩

theorem rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule024TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    ⟨TrigAndExpLaws.complex.sin, TrigAndExpLaws.complex.cos, TrigAndExpLaws.complex.sq⟩

/-- The written recurrence extends to arbitrary orders wherever its powers and quotients are defined. -/
def rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "f") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.body
      rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.result rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn6, hn4, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : m + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  clear hn4 hn5 hn6 hb10 hb20
  grind

theorem rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    ⟨TrigAndExpLaws.real.sin, TrigAndExpLaws.real.cos, TrigAndExpLaws.real.sq⟩

theorem rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_03_01Rule034TwoPowersOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    ⟨TrigAndExpLaws.complex.sin, TrigAndExpLaws.complex.cos, TrigAndExpLaws.complex.sq⟩

end OSR.Rubi
