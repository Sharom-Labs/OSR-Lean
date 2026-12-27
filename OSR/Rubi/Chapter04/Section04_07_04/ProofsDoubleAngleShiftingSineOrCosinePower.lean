module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules034To053OfThreePowersOfSinOrCos
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas.AffineDoubleAngle

@[expose] public section
noncomputable section

/-! # Trigonometric recurrences with the double-angle equations and written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Use the double-angle equations and the nonzero divisors of the recurrence. -/
def rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors : CalculusRule := { rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction with
  id := "integration.rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:39"
  conditions := [.or (.eq (.var "p") (.int 0))
      (.eq (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.int (-1))
        (.app2 .mul (.app2 .mul (.var "d") (.var "a")) (.pow (.var "b") (.int (-1))))))) (.int 0)),
    .or (.eq (.var "p") (.int 0))
      (.or (.eq (.var "d") (.app2 .mul (.int 2) (.var "b")))
      (.eq (.var "d") (.app2 .mul (.int (-2)) (.var "b")))),
    .ne (.var "b") (.int 0), .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (sn : ∀ u, I.sin (-u) = -I.sin u) (cs : ∀ u, I.cos (-u) = I.cos u) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors.conditions
      rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors.body rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors.result
      rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors, rubi04_07_04Rule041CosPowerTimesTwoSinPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hphase, hslope, hb3, horder⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.sin (a + b * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.sin (a + b * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => f * I.sin (a + b * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hbc.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + (-1)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e * I.cos (a + b * t)) (m + (-2)) = P.pow (e * I.cos (a + b * t)) m /
    (e * I.cos (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * I.sin (a + b * t)) (n + 1) = P.pow (f * I.sin (a + b * t)) n *
    (f * I.sin (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (f * I.sin (a + b * t)) (n + 2) = P.pow (f * I.sin (a + b * t)) n *
    (f * I.sin (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  have hAlign : p = 0 ∨ I.sin (c - d * a / b) = 0 ∧ (d = 2 * b ∨ d = -(2 * b)) := by
    rcases hphase with hp | hphase
    · exact Or.inl hp
    rcases hslope with hp | hslope
    · exact Or.inl hp
    have hphase' : I.sin (c - d * a / b) = 0 := by
      convert hphase.2 using 2; ring
    exact Or.inr ⟨hphase', hslope⟩
  have hv := hAlign.imp_right fun h => AffineDoubleAngle.values fc sn cs t hb3 h.2 h.1
  generalize hσ : I.cos (c - d * a / b) = σ at hv
  generalize P.pow (e * I.cos (a + b * t)) (m + (-1)) = W1 at *
  generalize P.pow (e * I.cos (a + b * t)) (m + (-2)) = W2 at *
  generalize P.pow (f * I.sin (a + b * t)) (n + 1) = W3 at *
  generalize P.pow (f * I.sin (a + b * t)) (n + 2) = W4 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W5 at *
  generalize P.pow (f * I.sin (a + b * t)) n = W6 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W7 at *
  have hsc7 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc9 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + p + 1 = w1 at *
  field_simp
  subst hw1
  rcases hv with hp | ⟨hb4, hb7, hb8⟩ | ⟨hb4, hb7, hb8⟩
  · rw [hp]
    grind
  · rw [hb7, hb8, hb4]
    linear_combination (2 * b * sn1 * cs1 * σ * W5 * W6 * W7 * (-p)) * hsc7
  · rw [hb7, hb8, hb4]
    linear_combination (-2 * b * sn1 * cs1 * σ * W5 * W6 * W7 * (-p)) * hsc7

theorem rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors_holds_real : rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors.HoldsForAllExponents .real :=
  rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Real.sin_neg Real.cos_neg

theorem rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors_holds_complex : rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule041CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Complex.sin_neg Complex.cos_neg

/-- Use the double-angle equations and the nonzero divisors of the recurrence. -/
def rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors : CalculusRule := { rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction with
  id := "integration.rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:40"
  conditions := [.or (.eq (.var "p") (.int 0))
      (.eq (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.int (-1))
        (.app2 .mul (.app2 .mul (.var "d") (.var "a")) (.pow (.var "b") (.int (-1))))))) (.int 0)),
    .or (.eq (.var "p") (.int 0))
      (.or (.eq (.var "d") (.app2 .mul (.int 2) (.var "b")))
      (.eq (.var "d") (.app2 .mul (.int (-2)) (.var "b")))),
    .ne (.var "b") (.int 0), .ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (sn : ∀ u, I.sin (-u) = -I.sin u) (cs : ∀ u, I.cos (-u) = I.cos u) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors.conditions
      rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors.body rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors.result
      rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors, rubi04_07_04Rule042TwoSinPowersTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hphase, hslope, hb3, horder⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.cos (a + b * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.cos (a + b * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => e * I.sin (a + b * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => f * I.cos (a + b * v)) hd4.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hbc.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.sin (a + b * t)) (m + (-1)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e * I.sin (a + b * t)) (m + (-2)) = P.pow (e * I.sin (a + b * t)) m /
    (e * I.sin (a + b * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * I.cos (a + b * t)) (n + 1) = P.pow (f * I.cos (a + b * t)) n *
    (f * I.cos (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (f * I.cos (a + b * t)) (n + 2) = P.pow (f * I.cos (a + b * t)) n *
    (f * I.cos (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  have hAlign : p = 0 ∨ I.sin (c - d * a / b) = 0 ∧ (d = 2 * b ∨ d = -(2 * b)) := by
    rcases hphase with hp | hphase
    · exact Or.inl hp
    rcases hslope with hp | hslope
    · exact Or.inl hp
    have hphase' : I.sin (c - d * a / b) = 0 := by
      convert hphase.2 using 2; ring
    exact Or.inr ⟨hphase', hslope⟩
  have hv := hAlign.imp_right fun h => AffineDoubleAngle.values fc sn cs t hb3 h.2 h.1
  generalize hσ : I.cos (c - d * a / b) = σ at hv
  generalize P.pow (e * I.sin (a + b * t)) (m + (-1)) = W1 at *
  generalize P.pow (e * I.sin (a + b * t)) (m + (-2)) = W2 at *
  generalize P.pow (f * I.cos (a + b * t)) (n + 1) = W3 at *
  generalize P.pow (f * I.cos (a + b * t)) (n + 2) = W4 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W5 at *
  generalize P.pow (f * I.cos (a + b * t)) n = W6 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W7 at *
  have hsc7 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc9 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + p + 1 = w1 at *
  field_simp
  subst hw1
  rcases hv with hp | ⟨hb4, hb7, hb8⟩ | ⟨hb4, hb7, hb8⟩
  · rw [hp]
    grind
  · rw [hb7, hb8, hb4]
    linear_combination (2 * b * sn1 * cs1 * σ * W5 * W6 * W7 * (p)) * hsc7
  · rw [hb7, hb8, hb4]
    linear_combination (-2 * b * sn1 * cs1 * σ * W5 * W6 * W7 * (p)) * hsc7

theorem rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors_holds_real : rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors.HoldsForAllExponents .real :=
  rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Real.sin_neg Real.cos_neg

theorem rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors_holds_complex : rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule042TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Complex.sin_neg Complex.cos_neg

/-- Use the double-angle equations and the nonzero divisors of the recurrence. -/
def rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors : CalculusRule := { rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction with
  id := "integration.rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:43"
  conditions := [.eq (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.int (-1))
        (.app2 .mul (.app2 .mul (.var "d") (.var "a")) (.pow (.var "b") (.int (-1)))))))) (.app2 .mul (.int 2) (.var "b")),
    .or (.eq (.var "d") (.app2 .mul (.int 2) (.var "b")))
      (.eq (.var "d") (.app2 .mul (.int (-2)) (.var "b"))),
    .ne (.var "b") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 0)] }

theorem rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (sn : ∀ u, I.sin (-u) = -I.sin u) (cs : ∀ u, I.cos (-u) = I.cos u) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors.conditions
      rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors.body rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors.result
      rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors, rubi04_07_04Rule045CosPowerTimesTwoSinPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hphase, hslope, hb3, horder⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.sin (a + b * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => f * I.sin (a + b * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hbc.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (f * I.sin (a + b * t)) (n + (-1)) = P.pow (f * I.sin (a + b * t)) n /
    (f * I.sin (a + b * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (e * I.cos (a + b * t)) (m + 1) = P.pow (e * I.cos (a + b * t)) m *
    (e * I.cos (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hphase' : d * I.cos (c - d * a / b) = 2 * b := by
    convert hphase.2 using 3; ring
  obtain ⟨hb7, hv⟩ := AffineDoubleAngle.signed_values fc sn cs t hb3 hslope hphase'
  generalize P.pow (f * I.sin (a + b * t)) (n + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W2 at *
  generalize P.pow (e * I.cos (a + b * t)) (m + 1) = W3 at *
  generalize P.pow (f * I.sin (a + b * t)) n = W4 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W5 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + n + 2 * p = w1 at *
  field_simp
  subst hw1
  rcases hv with ⟨hb4, hb8⟩ | ⟨hb4, hb8⟩
  · grind
  · rw [hb7, hb8, hb4]
    grind

theorem rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors_holds_real : rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors.HoldsForAllExponents .real :=
  rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Real.sin_neg Real.cos_neg

theorem rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors_holds_complex : rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule045CosPowerTimesTwoSinPowersReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Complex.sin_neg Complex.cos_neg

/-- Use the double-angle equations and the nonzero divisors of the recurrence. -/
def rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors : CalculusRule := { rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction with
  id := "integration.rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:44"
  conditions := [.eq (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.int (-1))
        (.app2 .mul (.app2 .mul (.var "d") (.var "a")) (.pow (.var "b") (.int (-1)))))))) (.app2 .mul (.int 2) (.var "b")),
    .or (.eq (.var "d") (.app2 .mul (.int 2) (.var "b")))
      (.eq (.var "d") (.app2 .mul (.int (-2)) (.var "b"))),
    .ne (.var "b") (.int 0), .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 0)] }

theorem rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (sn : ∀ u, I.sin (-u) = -I.sin u) (cs : ∀ u, I.cos (-u) = I.cos u) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors.conditions
      rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors.body rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors.result
      rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors, rubi04_07_04Rule046TwoSinPowersTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hphase, hslope, hb3, horder⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.cos (a + b * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.sin (c + d * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * I.sin (a + b * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => f * I.cos (a + b * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v))
    hbc.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (f * I.cos (a + b * t)) (n + (-1)) = P.pow (f * I.cos (a + b * t)) n /
    (f * I.cos (a + b * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (g * I.sin (c + d * t)) (p + (-1)) = P.pow (g * I.sin (c + d * t)) p /
    (g * I.sin (c + d * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (e * I.sin (a + b * t)) (m + 1) = P.pow (e * I.sin (a + b * t)) m *
    (e * I.sin (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hphase' : d * I.cos (c - d * a / b) = 2 * b := by
    convert hphase.2 using 3; ring
  obtain ⟨hb7, hv⟩ := AffineDoubleAngle.signed_values fc sn cs t hb3 hslope hphase'
  generalize P.pow (f * I.cos (a + b * t)) (n + (-1)) = W1 at *
  generalize P.pow (g * I.sin (c + d * t)) (p + (-1)) = W2 at *
  generalize P.pow (e * I.sin (a + b * t)) (m + 1) = W3 at *
  generalize P.pow (f * I.cos (a + b * t)) n = W4 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W5 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + n + 2 * p = w1 at *
  field_simp
  subst hw1
  rcases hv with ⟨hb4, hb8⟩ | ⟨hb4, hb8⟩
  · grind
  · rw [hb7, hb8, hb4]
    grind

theorem rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors_holds_real : rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors.HoldsForAllExponents .real :=
  rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Real.sin_neg Real.cos_neg

theorem rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors_holds_complex : rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule046TwoSinPowersTimesCosPowerReductionWithDoubleAngleDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Complex.sin_neg Complex.cos_neg

end OSR.Rubi
