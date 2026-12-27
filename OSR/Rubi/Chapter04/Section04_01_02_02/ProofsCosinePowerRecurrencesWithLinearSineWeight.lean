module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules029To032OfCosPowerAndPowerOfLinearInSinAndLinearInSinByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Cosine recurrences with a linear weight in sine and no order selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written recurrence without order and integrality selection tests. -/
def rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I):
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.body
        rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.result
      rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions, rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hg2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real
  :=
  rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule032CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- The written recurrence without order and integrality selection tests. -/
def rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.var "p")) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.body
      rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions, rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hg1, hn5, hn6, hn7⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hbs : b ^ 2 ≠ 0 := pow_ne_zero 2 hg1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1m.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul ((hs.const_mul _).const_add _)).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw2 : m + p = w2 at *
  generalize hw3 : m + p + 1 = w3 at *
  field_simp
  subst hw2 hw3 hz1 hz2
  clear hn5 hn6 hn7 hg1 hb10 hb20
  grind

theorem rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule033CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The written recurrence without order and integrality selection tests. -/
def rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.body
      rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions, rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hn3 := (mul_ne_zero_iff.mp hb10).1
  have hg1 : g ^ 2 ≠ 0 := pow_ne_zero 2 hn3
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb2p.self_of_nhds ((hs.const_mul _).const_add _))).mul
    ((hs.const_mul _).const_add _)).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20, K.pow_add_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  clear hn1 hn2 hn3 hn5 hg1 hb10 hb20
  grind

theorem rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule034CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end OSR.Rubi
