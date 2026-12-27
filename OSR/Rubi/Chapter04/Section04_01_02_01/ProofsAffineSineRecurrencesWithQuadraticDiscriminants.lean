module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule057PowerOfLinearInSinTimesSquareOfLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule060TwoPowersOfLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules020To022OfPowerOfLinearInSinAndLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Affine sine recurrences without power or ordering selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written recurrence with just its formula conditions. -/
def rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.body
        rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.result
      rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionNondegenerate, rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hn2, hn3, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  grind

theorem rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real
  :=
  rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule021PowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- The written recurrence with just its formula conditions. -/
def rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyNondegenerate with
  id := "integration.rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions.conditions
      rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions.body
      rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions.result rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions, rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn2, hn3, hn4, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1
  clear hn2 hn3 hn4 hn5 hb10
  grind

theorem rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions_holds_real : rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The written recurrence with just its formula conditions. -/
def rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions.body
      rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn3, hn4, hn5, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1k := hb1.mono fun x h => Toolkit.pow_defined_add_neg_three K h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1n.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20, Toolkit.pow_add_neg_three K _ hb10]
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
  clear hn3 hn4 hn5 hn6 hb10 hb20
  grind

theorem rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule060TwoPowersOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end OSR.Rubi
