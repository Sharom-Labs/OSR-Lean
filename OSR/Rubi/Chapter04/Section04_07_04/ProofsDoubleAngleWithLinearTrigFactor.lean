module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules018To033OfTwoPowersOfSinOrCos
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas.AffineDoubleAngle

@[expose] public section
noncomputable section

/-! # Trigonometric recurrences with the double-angle equations and written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Use the double-angle equations and the nonzero divisors of the recurrence. -/
def rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors : CalculusRule := { rubi04_07_04Rule020CosTimesSinPowerReduction with
  id := "integration.rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:20"
  conditions := [.or (.eq (.var "p") (.int 0))
    (.eq (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.int (-2)) (.var "a")))) (.int 1)),
    .eq (.var "d") (.app2 .mul (.int 2) (.var "b")),
    .ne (.var "b") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors.conditions
      rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors.body rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors.result
      rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors, rubi04_07_04Rule020CosTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hphase, hb4, hb3, horder⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬2 * p + 1 = 0 := horder
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hd1 h1 hp1
  rcases hphase with hp0 | hphase
  · simp only [hp0, mul_zero, zero_mul, zero_add, add_zero]
    field_simp
    grind
  · have hphase' : I.cos (c - 2 * a) = 1 := by
      convert hphase using 2; ring
    have hs0 : I.sin (c - 2 * a) = 0 := by
      have h := fc.sq (c - 2 * a)
      simpa [hphase', pow_eq_zero_iff] using h
    have hb6 : c + d * t = (2 * (a + b * t)) + (c - 2 * a) := by
      rw [hb4]
      ring
    have hb7 : I.sin (c + d * t) = 2 * I.sin (a + b * t) * I.cos (a + b * t) := by
      rw [hb6, fc.sin_add, fc.sin_two, hs0, hphase', mul_one, mul_zero, add_zero]
    have hb8 : I.cos (c + d * t) = 1 - 2 * I.sin (a + b * t) ^ 2 := by
      rw [hb6, fc.cos_add, fc.cos_two, hs0, hphase', mul_one, mul_zero, sub_zero]
    generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W1 at *
    generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
    have hsc2 := fc.sq (a + b * t)
    generalize I.sin (a + b * t) = sn1 at *
    generalize I.cos (a + b * t) = cs1 at *
    have hsc4 := fc.sq (c + d * t)
    generalize I.sin (c + d * t) = sn2 at *
    generalize I.cos (c + d * t) = cs2 at *
    have hba_g : g ≠ 0 := by
      rintro rfl
      simp at hba0
    have hba_sn2 : sn2 ≠ 0 := by
      rintro rfl
      simp at hba0
    generalize hw1 : 2 * p + 1 = w1 at *
    field_simp
    subst hw1
    grind

theorem rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors_holds_real : rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors.HoldsForAllExponents .real :=
  rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors_holds_complex : rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule020CosTimesSinPowerReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Use the double-angle equations and the nonzero divisors of the recurrence. -/
def rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors : CalculusRule := { rubi04_07_04Rule021SinTimesSinPowerReduction with
  id := "integration.rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:21"
  conditions := [.or (.eq (.var "p") (.int 0))
    (.eq (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.int (-2)) (.var "a")))) (.int 1)),
    .eq (.var "d") (.app2 .mul (.int 2) (.var "b")),
    .ne (.var "b") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.int 0)] }

theorem rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors.conditions
      rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors.body rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors.result
      rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors, rubi04_07_04Rule021SinTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hphase, hb4, hb3, horder⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬2 * p + 1 = 0 := horder
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hd1 h1 hp1
  rcases hphase with hp0 | hphase
  · simp only [hp0, mul_zero, zero_mul, zero_add, add_zero]
    field_simp
    grind
  · have hphase' : I.cos (c - 2 * a) = 1 := by
      convert hphase using 2; ring
    have hs0 : I.sin (c - 2 * a) = 0 := by
      have h := fc.sq (c - 2 * a)
      simpa [hphase', pow_eq_zero_iff] using h
    have hb6 : c + d * t = (2 * (a + b * t)) + (c - 2 * a) := by
      rw [hb4]
      ring
    have hb7 : I.sin (c + d * t) = 2 * I.sin (a + b * t) * I.cos (a + b * t) := by
      rw [hb6, fc.sin_add, fc.sin_two, hs0, hphase', mul_one, mul_zero, add_zero]
    have hb8 : I.cos (c + d * t) = 1 - 2 * I.sin (a + b * t) ^ 2 := by
      rw [hb6, fc.cos_add, fc.cos_two, hs0, hphase', mul_one, mul_zero, sub_zero]
    generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W1 at *
    generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
    have hsc2 := fc.sq (a + b * t)
    generalize I.sin (a + b * t) = sn1 at *
    generalize I.cos (a + b * t) = cs1 at *
    have hsc4 := fc.sq (c + d * t)
    generalize I.sin (c + d * t) = sn2 at *
    generalize I.cos (c + d * t) = cs2 at *
    have hba_g : g ≠ 0 := by
      rintro rfl
      simp at hba0
    have hba_sn2 : sn2 ≠ 0 := by
      rintro rfl
      simp at hba0
    generalize hw1 : 2 * p + 1 = w1 at *
    field_simp
    subst hw1
    grind

theorem rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors_holds_real : rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors.HoldsForAllExponents .real :=
  rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors_holds_complex : rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule021SinTimesSinPowerReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Use the double-angle equations and the nonzero divisors of the recurrence. -/
def rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors : CalculusRule := { rubi04_07_04Rule022CosTimesSinPowerReduction with
  id := "integration.rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:22"
  conditions := [.eq (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.int (-1))
        (.app2 .mul (.app2 .mul (.var "d") (.var "a")) (.pow (.var "b") (.int (-1)))))))) (.app2 .mul (.int 2) (.var "b")),
    .or (.eq (.var "d") (.app2 .mul (.int 2) (.var "b")))
      (.eq (.var "d") (.app2 .mul (.int (-2)) (.var "b"))),
    .ne (.var "b") (.int 0), .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (sn : ∀ u, I.sin (-u) = -I.sin u) (cs : ∀ u, I.cos (-u) = I.cos u) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors.conditions
      rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors.body rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors.result
      rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors, rubi04_07_04Rule022CosTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hphase, hslope, hb3, horder⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  have hphase' : d * I.cos (c - d * a / b) = 2 * b := by
    convert hphase.2 using 3; ring
  obtain ⟨hb7, hv⟩ := AffineDoubleAngle.signed_values fc sn cs t hb3 hslope hphase'
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  rcases hv with ⟨hb4, hb8⟩ | ⟨hb4, hb8⟩
  · grind
  · rw [hb7, hb8, hb4]
    grind

theorem rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors_holds_real : rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors.HoldsForAllExponents .real :=
  rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Real.sin_neg Real.cos_neg

theorem rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors_holds_complex : rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule022CosTimesSinPowerReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Complex.sin_neg Complex.cos_neg

/-- Use the double-angle equations and the nonzero divisors of the recurrence. -/
def rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors : CalculusRule := { rubi04_07_04Rule023SinTimesSinPowerReduction with
  id := "integration.rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:23"
  conditions := [.eq (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.int (-1))
        (.app2 .mul (.app2 .mul (.var "d") (.var "a")) (.pow (.var "b") (.int (-1)))))))) (.app2 .mul (.int 2) (.var "b")),
    .or (.eq (.var "d") (.app2 .mul (.int 2) (.var "b")))
      (.eq (.var "d") (.app2 .mul (.int (-2)) (.var "b"))),
    .ne (.var "b") (.int 0), .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (sn : ∀ u, I.sin (-u) = -I.sin u) (cs : ∀ u, I.cos (-u) = I.cos u) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors.conditions
      rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors.body rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors.result
      rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors, rubi04_07_04Rule023SinTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hba := hF
  obtain ⟨hphase, hslope, hb3, horder⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (g * I.sin (c + d * t)) (p + 1) = P.pow (g * I.sin (c + d * t)) p *
    (g * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  have hphase' : d * I.cos (c - d * a / b) = 2 * b := by
    convert hphase.2 using 3; ring
  obtain ⟨hb7, hv⟩ := AffineDoubleAngle.signed_values fc sn cs t hb3 hslope hphase'
  generalize P.pow (g * I.sin (c + d * t)) (p + 1) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W2 at *
  have hsc2 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  rcases hv with ⟨hb4, hb8⟩ | ⟨hb4, hb8⟩
  · grind
  · rw [hb7, hb8, hb4]
    grind

theorem rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors_holds_real : rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors.HoldsForAllExponents .real :=
  rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Real.sin_neg Real.cos_neg

theorem rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors_holds_complex : rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule023SinTimesSinPowerReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Complex.sin_neg Complex.cos_neg

end OSR.Rubi
