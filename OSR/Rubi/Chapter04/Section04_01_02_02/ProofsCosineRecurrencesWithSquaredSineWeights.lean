module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Squared sine recurrences without selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written formula with only its algebraic and denominator conditions. -/
def rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "p"))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions.body
      rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, he2, hn3, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hn2 : b ≠ 0 := by
    intro h
    have ha : a = 0 := by simpa [h] using he1
    exact hb20 (by simp [h, ha])
  have hg := (mul_ne_zero_iff.mp hb10).1
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hg1 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb2p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20, K.pow_add_two _ hb10, K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp [*]
    subst hw1 hz1 hz2
    grind
  · field_simp [*]
    subst hw1 hz1 hz2
    grind

theorem rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule038CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The written formula with only its algebraic and denominator conditions. -/
def rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate with
  id := "integration.rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions.conditions
      rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions.body
      rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions.result rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions, rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn3, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hn2 : a ≠ 0 := by
    intro h
    have hb : b = 0 := by simpa [h] using he1
    exact hb20 (by simp [h, hb])
  have hg := (mul_ne_zero_iff.mp hb10).1
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : 2 * m + p + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp [*]
    subst hw1 hz1 hz2
    grind
  · have hb : b ≠ 0 := neg_ne_zero.mp hn2
    have ha2 : (-b) ^ 2 ≠ 0 := pow_ne_zero 2 hn2
    field_simp [*]
    subst hw1 hz1 hz2
    grind

theorem rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions_holds_real : rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule045CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The written formula with only its algebraic and denominator conditions. -/
def rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2)) (.int 0)] }

theorem rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions.body
      rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn2, hn3, hn5⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hg := (mul_ne_zero_iff.mp hb10).1
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb2p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : m + p + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  linear_combination (U * V * g * (-b * (m + 1))) * hsc

theorem rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule046CosPowerTimesSinSquaredTimesPowerOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end OSR.Rubi
