module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules001To017OfTwoPowersOfSinOrCos
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas.DoubleAngle
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.7.4 #10: the derivative of the stated result. -/
theorem rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm_holds_real : rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.conditions
    rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.body rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.result
  intro env hcs t hF
  simp [rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  simp only [Toolkit.real_pow_defined_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hc, ⟨hb, hd⟩, hp, hm⟩ := hcs
  have b0 := Toolkit.base_ne_zero_of_neg_one_power id hb
  obtain rfl : d = 2 * b := by
    field_simp at hd
    linarith
  obtain rfl : c = 2 * a := by
    have h : b * (c - 2 * a) = 0 := by linear_combination hc
    linarith [(mul_eq_zero.1 h).resolve_left b0]
  have hV : ∀ᶠ x in 𝓝 t, 0 < g * Real.sin (2 * a + 2 * b * x) := by
    filter_upwards [h2] with x h
    rcases h with h | ⟨-, k, hk⟩
    · exact h
    · exact absurd ((FieldInterpretation.real.toInt?_eq _ _).2 hk) (hp k)
  have v0 := hV.self_of_nhds
  have g0 : g ≠ 0 := left_ne_zero_of_mul v0.ne'
  have m0 : m ≠ 0 := by
    rintro rfl
    exact hp (-1) ((FieldInterpretation.real.toInt?_eq _ _).2 (by push_cast; linarith))
  have hu := h1.self_of_nhds
  have u0 : e * Real.cos (a + b * t) ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have f0 := right_ne_zero_of_mul u0
  have e0 := left_ne_zero_of_mul u0
  have l1 : HasDerivAt (fun v => a + b * v) b t :=
    (((hasDerivAt_id t).const_mul b).const_add a).congr_deriv (mul_one b)
  have l2 : HasDerivAt (fun v => 2 * a + 2 * b * v) (2 * b) t :=
    (((hasDerivAt_id t).const_mul (2 * b)).const_add (2 * a)).congr_deriv (mul_one _)
  have d1 := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := fun v => e * Real.cos (a + b * v)) hu
    (l1.cos.const_mul e)
  have d2 := PowerDerivativeLaws.real.hasDerivAt_comp_div
    (f := fun v => g * Real.sin (2 * a + 2 * b * v)) (p := p + 1) (Or.inl v0) (l2.sin.const_mul g)
  refine ⟨⟨⟨h1, hV.mono fun x h => Or.inl h⟩, Or.inl ⟨⟨b0, g0⟩, m0⟩⟩, ?_⟩
  refine ((d1.fun_mul d2).mul_const _).fun_neg.congr_deriv ?_
  rw [PowerDerivativeLaws.real.pow_add_one p v0.ne']
  have hp' : p + 1 = -m / 2 := by linarith
  have hs : Real.sin (2 * a + 2 * b * t) = 2 * Real.sin (a + b * t) * Real.cos (a + b * t) := by
    rw [← Real.sin_two_mul]
    ring_nf
  have hk : Real.cos (2 * a + 2 * b * t) = Real.cos (a + b * t) ^ 2 - Real.sin (a + b * t) ^ 2 := by
    rw [← Real.cos_two_mul']
    ring_nf
  have h1 := Real.sin_sq_add_cos_sq (a + b * t)
  rw [hp']
  change -((_ * PowerExtension.real.pow (e * Real.cos (a + b * t)) m * _ / _ * _ + _) * _) =
    PowerExtension.real.pow (e * Real.cos (a + b * t)) m *
      PowerExtension.real.pow (g * Real.sin (2 * a + 2 * b * t)) p
  have hw := right_ne_zero_of_mul v0.ne'
  generalize PowerExtension.real.pow (e * Real.cos (a + b * t)) m = A
  generalize PowerExtension.real.pow (g * Real.sin (2 * a + 2 * b * t)) p = B
  rw [hs] at hw
  rw [hs, hk]
  have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have c0 := right_ne_zero_of_mul hw
  generalize Real.sin (a + b * t) = s at *
  generalize Real.cos (a + b * t) = k at *
  field_simp
  linear_combination A * B * h1

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm`, for ℝ and ℂ. -/
theorem rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm.conditions rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm.body rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hp, hm, -⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
  have p0 : env "p" + 1 ≠ 0 := fun h => hp ⟨-1, by push_cast; linear_combination h⟩
  have h3 : P.powDefined (env "e" * I.cos (env "a" + env "b" * t)) (env "m" + -1 * 2) :=
    by simpa using L.pow.shift_defined _ _ (-2) hF.self_of_nhds.1
  obtain ⟨-, hD⟩ := Section04_07_04.hasDerivAt_pow_mul_pow L (Section04_07_04.hasDerivAt_mul_cos L.fn (env "e") (env "a") (env "b") t)
    (Section04_07_04.hasDerivAt_mul_sin L.fn (env "g") (2 * env "a") (2 * env "b") t) h3 hF.self_of_nhds.2
  have x0 := L.pow.ne_zero _ _ hF.self_of_nhds.1
  have y0 := L.pow.ne_zero _ _ hF.self_of_nhds.2
  have g0 := left_ne_zero_of_mul y0
  have hq : P.pow (env "e" * I.cos (env "a" + env "b" * t)) (env "m" + -1 * 2) * (env "e" * I.cos (env "a" + env "b" * t)) ^ 2 =
      P.pow (env "e" * I.cos (env "a" + env "b" * t)) (env "m") := by
    have := L.pow.pow_add_int (env "e" * I.cos (env "a" + env "b" * t)) (env "m" + -1 * 2) 2 x0
    rw [← zpow_natCast, Nat.cast_ofNat, ← this]
    congr 1
    push_cast
    ring
  refine ⟨_, _, ((hD.const_mul (env "e" ^ 2)).mul_const (2 * env "b" * env "g" * (env "p" + 1))⁻¹), ?_, hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · obtain ⟨hs, hk⟩ := Section04_07_04.sin_and_cos_double_angle L.fn (env "a") (env "b") t
    have h6 := L.fn.sq (env "a" + env "b" * t)
    rw [← hq]
    rw [hs] at y0
    rw [hs, hk]
    have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul y0)
    have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul y0))
    have e0 := left_ne_zero_of_mul x0
    clear hF hD hq h3
    generalize P.pow (env "e" * I.cos (env "a" + env "b" * t)) _ = A
    generalize P.pow (env "g" * _) _ = B
    generalize I.sin (env "a" + env "b" * t) = s at *
    generalize I.cos (env "a" + env "b" * t) = k at *
    field_simp
    linear_combination A * B * ((env "p" + 1) * h6 + s ^ 2 * hm)
  · exact ⟨⟨by simpa using L.pow.shift_defined _ _ (-2) hv.1, by simpa using L.pow.shift_defined _ _ 1 hv.2⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) g0) p0⟩

theorem rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm_holds_real : rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm.HoldsForAllExponents .real := rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm_holds_complex : rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm_holds_of_laws InterpretationLaws.complex

/-- `rubi04_07_04Rule009TwoSinPowersClosedForm`, for ℝ and ℂ. -/
theorem rubi04_07_04Rule009TwoSinPowersClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule009TwoSinPowersClosedForm.conditions rubi04_07_04Rule009TwoSinPowersClosedForm.body rubi04_07_04Rule009TwoSinPowersClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule009TwoSinPowersClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hp, hm, -⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
  have p0 : env "p" + 1 ≠ 0 := fun h => hp ⟨-1, by push_cast; linear_combination h⟩
  have h3 : P.powDefined (env "e" * I.sin (env "a" + env "b" * t)) (env "m" + -1 * 2) :=
    by simpa using L.pow.shift_defined _ _ (-2) hF.self_of_nhds.1
  obtain ⟨-, hD⟩ := Section04_07_04.hasDerivAt_pow_mul_pow L (Section04_07_04.hasDerivAt_mul_sin L.fn (env "e") (env "a") (env "b") t)
    (Section04_07_04.hasDerivAt_mul_sin L.fn (env "g") (2 * env "a") (2 * env "b") t) h3 hF.self_of_nhds.2
  have x0 := L.pow.ne_zero _ _ hF.self_of_nhds.1
  have y0 := L.pow.ne_zero _ _ hF.self_of_nhds.2
  have g0 := left_ne_zero_of_mul y0
  have hq : P.pow (env "e" * I.sin (env "a" + env "b" * t)) (env "m" + -1 * 2) * (env "e" * I.sin (env "a" + env "b" * t)) ^ 2 =
      P.pow (env "e" * I.sin (env "a" + env "b" * t)) (env "m") := by
    have := L.pow.pow_add_int (env "e" * I.sin (env "a" + env "b" * t)) (env "m" + -1 * 2) 2 x0
    rw [← zpow_natCast, Nat.cast_ofNat, ← this]
    congr 1
    push_cast
    ring
  refine ⟨_, _, ((hD.const_mul (-1 * env "e" ^ 2)).mul_const (2 * env "b" * env "g" * (env "p" + 1))⁻¹), ?_, hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · obtain ⟨hs, hk⟩ := Section04_07_04.sin_and_cos_double_angle L.fn (env "a") (env "b") t
    have h6 := L.fn.sq (env "a" + env "b" * t)
    rw [← hq]
    rw [hs] at y0
    rw [hs, hk]
    have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul y0)
    have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul y0))
    have e0 := left_ne_zero_of_mul x0
    clear hF hD hq h3
    generalize P.pow (env "e" * I.sin (env "a" + env "b" * t)) _ = A
    generalize P.pow (env "g" * _) _ = B
    generalize I.sin (env "a" + env "b" * t) = s at *
    generalize I.cos (env "a" + env "b" * t) = k at *
    field_simp
    linear_combination A * B * (k ^ 2 * hm - (env "p" + 1) * h6)
  · exact ⟨⟨by simpa using L.pow.shift_defined _ _ (-2) hv.1, by simpa using L.pow.shift_defined _ _ 1 hv.2⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero b0) g0) p0⟩

theorem rubi04_07_04Rule009TwoSinPowersClosedForm_holds_real : rubi04_07_04Rule009TwoSinPowersClosedForm.HoldsForAllExponents .real := rubi04_07_04Rule009TwoSinPowersClosedForm_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule009TwoSinPowersClosedForm_holds_complex : rubi04_07_04Rule009TwoSinPowersClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_04Rule009TwoSinPowersClosedForm_holds_of_laws InterpretationLaws.complex

/-- `rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm`, for ℝ and ℂ. -/
theorem rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.conditions rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.body rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hp, hm⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
  have p0 : env "p" + 1 ≠ 0 := fun h => hp ⟨-1, by push_cast; linear_combination h⟩
  have m0 : env "m" ≠ 0 := fun h => p0 (mul_left_cancel₀ (two_ne_zero (α := 𝕜)) (by linear_combination hm - h))
  obtain ⟨-, hD⟩ := Section04_07_04.hasDerivAt_pow_mul_pow L (Section04_07_04.hasDerivAt_mul_cos L.fn (env "e") (env "a") (env "b") t)
    (Section04_07_04.hasDerivAt_mul_sin L.fn (env "g") (2 * env "a") (2 * env "b") t) hF.self_of_nhds.1 hF.self_of_nhds.2
  have x0 := L.pow.ne_zero _ _ hF.self_of_nhds.1
  have y0 := L.pow.ne_zero _ _ hF.self_of_nhds.2
  have g0 := left_ne_zero_of_mul y0
  refine ⟨_, _, ((hD.const_mul (-1)).mul_const (env "b" * env "g" * env "m")⁻¹), ?_, hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · obtain ⟨hs, hk⟩ := Section04_07_04.sin_and_cos_double_angle L.fn (env "a") (env "b") t
    have h6 := L.fn.sq (env "a" + env "b" * t)

    rw [hs] at y0
    rw [hs, hk]
    have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul y0)
    have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul y0))
    have e0 := left_ne_zero_of_mul x0
    clear hF hD
    generalize P.pow (env "e" * I.cos (env "a" + env "b" * t)) _ = A
    generalize P.pow (env "g" * _) _ = B
    generalize I.sin (env "a" + env "b" * t) = s at *
    generalize I.cos (env "a" + env "b" * t) = k at *
    field_simp
    linear_combination A * B * (1 - 2 * s ^ 2) * hm
  · exact ⟨⟨hv.1, by simpa using L.pow.shift_defined _ _ 1 hv.2⟩, mul_ne_zero (mul_ne_zero b0 g0) m0⟩

theorem rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm_holds_complex : rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
