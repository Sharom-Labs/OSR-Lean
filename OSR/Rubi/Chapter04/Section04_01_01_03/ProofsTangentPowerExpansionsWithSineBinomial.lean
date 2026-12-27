module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.ProofsRules024To072OfLinearInSinByExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The written formula without the order tests used to select it. -/
def rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests : CalculusRule := { rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion with
  id := "integration.rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests"
  conditions := [] }

private theorem rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests.conditions rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests.body
      rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests.result rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests, rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hE : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) ^ 4 = 0 ∨
      P.powDefined (I.cos (e + f * x) ^ 4) (-1) :=
    hb1.mono fun x h => Or.inl (pow_ne_zero 4 (tri.2.2.2.2 _ h))
  have hc0 := tri.2.2.2.2 _ hb1.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (h1.add (h2.neg)).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  field_simp
  subst hz2
  clear hb20 tri
  grind

theorem rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests_holds_real :
    rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests_holds_complex :
    rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule009TanFourthPowerTimesPowerOfLinearInSinExpansionWithoutSelectionTests_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- The written formula without the order tests used to select it. -/
def rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors : CalculusRule := { rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion with
  id := "integration.rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

private theorem rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors.conditions rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors.body
      rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors.result rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors, rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have he1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  have hE1 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 3 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 3)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  have hE2 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 4 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 4)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz1
    clear hg1 hg2 hg3 hb10 hb30 tri hc0 hs0
    grind
  · field_simp
    subst hz1
    clear hg1 hg2 hg3 hb10 hb30 tri hc0 hs0
    grind

theorem rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors_holds_real :
    rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors_holds_complex :
    rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- The written formula without the order tests used to select it. -/
def rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors : CalculusRule := { rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion with
  id := "integration.rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

private theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors.conditions rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors.body rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors.result rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors, rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, ConditionHoldsWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn1 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hr : ∀ᶠ x in 𝓝 t, ¬I.sin (e + f * x) ^ 2 = 0 ∨
      P.powDefined (I.sin (e + f * x) ^ 2) (-1) := hb2.mono fun x h => Or.inl (pow_ne_zero 2
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h']))
  have hr' : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) = 0 ∨
      P.powDefined (I.cos (e + f * x)) (-1) := hb2.mono fun x h => Or.inl
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h'])
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (g * I.tan (e + f * t)) p = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz3
  clear hn1 hb20 hb30 hb2c tri hc0 hs0
  grind

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors_holds_real :
    rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors_holds_complex :
    rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

/-- The written formula without the order tests used to select it. -/
def rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors : CalculusRule := { rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate with
  id := "integration.rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors"
  conditions := [.ne (.var "a") (.int 0)] }

private theorem rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors.conditions
      rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors.body
      rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors.result rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionNondegenerate, rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *

  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have hn2 := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬g = 0 := by grind
  have hg3 : ¬g ^ 2 = 0 := by grind
  have hr : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) ^ 2 = 0 ∨
      P.powDefined (I.cos (e + f * x) ^ 2) (-1) := hb2.mono fun x h => Or.inl (pow_ne_zero 2
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h']))
  have hr' : ∀ᶠ x in 𝓝 t, ¬I.cos (e + f * x) = 0 ∨
      P.powDefined (I.cos (e + f * x)) (-1) := hb2.mono fun x h => Or.inl
        fun h' => K.ne_zero _ _ h (by simp [tri.1, h'])
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  refine (((h1.const_mul _).add ((h2.const_mul _).neg)).add ((h3.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb20, K.pow_add_two _ hb20]
  generalize P.pow (g * I.tan (e + f * t)) p = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz3 : a + b * sn = z3 at *
  clear trig
  field_simp
  subst hz3
  clear hn2 hg1 hg2 hg3 hb20 hb30 hb2c tri hc0 hs0
  grind

theorem rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors_holds_real :
    rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors_holds_complex :
    rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

end OSR.Rubi
