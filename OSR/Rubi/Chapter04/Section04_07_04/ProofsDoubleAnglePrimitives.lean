module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules001To017OfTwoPowersOfSinOrCos
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules034To053OfThreePowersOfSinOrCos
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas.DoubleAngle
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Double-angle primitives at the written divisors

The balanced orders make the derivative a single product of the source
powers. Whether `p` happens to be an integer is irrelevant to the integer
shifts used by the derivative. The scalar divisor, however, must be nonzero.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written primitive uses its balance and its actual scalar divisor. -/
def rubi04_07_04Rule008CosPowerTimesSinPowerClosedFormAtWrittenDivisor : CalculusRule := { rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm with
  id := "integration.rubi04_07_04Rule008CosPowerTimesSinPowerClosedFormAtWrittenDivisor"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:8"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi04_07_04Rule008CosPowerTimesSinPowerClosedFormAtWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule008CosPowerTimesSinPowerClosedFormAtWrittenDivisor.conditions rubi04_07_04Rule008CosPowerTimesSinPowerClosedFormAtWrittenDivisor.body rubi04_07_04Rule008CosPowerTimesSinPowerClosedFormAtWrittenDivisor.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule008CosPowerTimesSinPowerClosedFormAtWrittenDivisor, rubi04_07_04Rule008CosPowerTimesSinPowerClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hm, p0⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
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

theorem rubi04_07_04Rule008CosPowerTimesSinPowerClosedFormAtWrittenDivisor_holds_real : rubi04_07_04Rule008CosPowerTimesSinPowerClosedFormAtWrittenDivisor.HoldsForAllExponents .real := rubi04_07_04Rule008CosPowerTimesSinPowerClosedFormAtWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule008CosPowerTimesSinPowerClosedFormAtWrittenDivisor_holds_complex : rubi04_07_04Rule008CosPowerTimesSinPowerClosedFormAtWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule008CosPowerTimesSinPowerClosedFormAtWrittenDivisor_holds_of_laws InterpretationLaws.complex


/-- The written primitive uses its balance and its actual scalar divisor. -/
def rubi04_07_04Rule009TwoSinPowersClosedFormAtWrittenDivisor : CalculusRule := { rubi04_07_04Rule009TwoSinPowersClosedForm with
  id := "integration.rubi04_07_04Rule009TwoSinPowersClosedFormAtWrittenDivisor"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:9"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2),
    .eq (.app2 .add (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi04_07_04Rule009TwoSinPowersClosedFormAtWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule009TwoSinPowersClosedFormAtWrittenDivisor.conditions rubi04_07_04Rule009TwoSinPowersClosedFormAtWrittenDivisor.body rubi04_07_04Rule009TwoSinPowersClosedFormAtWrittenDivisor.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule009TwoSinPowersClosedFormAtWrittenDivisor, rubi04_07_04Rule009TwoSinPowersClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hm, p0⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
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

theorem rubi04_07_04Rule009TwoSinPowersClosedFormAtWrittenDivisor_holds_real : rubi04_07_04Rule009TwoSinPowersClosedFormAtWrittenDivisor.HoldsForAllExponents .real := rubi04_07_04Rule009TwoSinPowersClosedFormAtWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule009TwoSinPowersClosedFormAtWrittenDivisor_holds_complex : rubi04_07_04Rule009TwoSinPowersClosedFormAtWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule009TwoSinPowersClosedFormAtWrittenDivisor_holds_of_laws InterpretationLaws.complex


/-- The written primitive uses its balance and its actual scalar divisor. -/
def rubi04_07_04Rule010CosPowerTimesSinPowerClosedFormAtWrittenDivisor : CalculusRule := { rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm with
  id := "integration.rubi04_07_04Rule010CosPowerTimesSinPowerClosedFormAtWrittenDivisor"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:10"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .ne (.var "m") (.int 0)] }

private theorem rubi04_07_04Rule010CosPowerTimesSinPowerClosedFormAtWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule010CosPowerTimesSinPowerClosedFormAtWrittenDivisor.conditions rubi04_07_04Rule010CosPowerTimesSinPowerClosedFormAtWrittenDivisor.body rubi04_07_04Rule010CosPowerTimesSinPowerClosedFormAtWrittenDivisor.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule010CosPowerTimesSinPowerClosedFormAtWrittenDivisor, rubi04_07_04Rule010CosPowerTimesSinPowerClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hm, m0⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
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

theorem rubi04_07_04Rule010CosPowerTimesSinPowerClosedFormAtWrittenDivisor_holds_real : rubi04_07_04Rule010CosPowerTimesSinPowerClosedFormAtWrittenDivisor.HoldsForAllExponents .real := rubi04_07_04Rule010CosPowerTimesSinPowerClosedFormAtWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule010CosPowerTimesSinPowerClosedFormAtWrittenDivisor_holds_complex : rubi04_07_04Rule010CosPowerTimesSinPowerClosedFormAtWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule010CosPowerTimesSinPowerClosedFormAtWrittenDivisor_holds_of_laws InterpretationLaws.complex


/-- The written primitive uses its balance and its actual scalar divisor. -/
def rubi04_07_04Rule011TwoSinPowersClosedFormAtWrittenDivisor : CalculusRule := { rubi04_07_04Rule011TwoSinPowersClosedForm with
  id := "integration.rubi04_07_04Rule011TwoSinPowersClosedFormAtWrittenDivisor"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:11"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .ne (.var "m") (.int 0)] }

private theorem rubi04_07_04Rule011TwoSinPowersClosedFormAtWrittenDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule011TwoSinPowersClosedFormAtWrittenDivisor.conditions rubi04_07_04Rule011TwoSinPowersClosedFormAtWrittenDivisor.body rubi04_07_04Rule011TwoSinPowersClosedFormAtWrittenDivisor.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule011TwoSinPowersClosedFormAtWrittenDivisor, rubi04_07_04Rule011TwoSinPowersClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨h1, ⟨-, h2⟩, hm, m0⟩ := hc
  obtain ⟨b0, hc, hd⟩ := Section04_07_04.eq_two_mul_of_proportional_ratio_two h1 h2
  rw [hc, hd] at hF ⊢
  obtain ⟨-, hD⟩ := Section04_07_04.hasDerivAt_pow_mul_pow L (Section04_07_04.hasDerivAt_mul_sin L.fn (env "e") (env "a") (env "b") t)
    (Section04_07_04.hasDerivAt_mul_sin L.fn (env "g") (2 * env "a") (2 * env "b") t) hF.self_of_nhds.1 hF.self_of_nhds.2
  have x0 := L.pow.ne_zero _ _ hF.self_of_nhds.1
  have y0 := L.pow.ne_zero _ _ hF.self_of_nhds.2
  have g0 := left_ne_zero_of_mul y0
  refine ⟨_, _, (hD.mul_const (env "b" * env "g" * env "m")⁻¹), ?_, hF.mono fun v hv => ⟨?_, by ring⟩⟩
  · obtain ⟨hs, hk⟩ := Section04_07_04.sin_and_cos_double_angle L.fn (env "a") (env "b") t
    have h6 := L.fn.sq (env "a" + env "b" * t)

    rw [hs] at y0
    rw [hs, hk]
    have c0 := right_ne_zero_of_mul (right_ne_zero_of_mul y0)
    have s0 := right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul y0))
    have e0 := left_ne_zero_of_mul x0
    clear hF hD
    generalize P.pow (env "e" * I.sin (env "a" + env "b" * t)) _ = A
    generalize P.pow (env "g" * _) _ = B
    generalize I.sin (env "a" + env "b" * t) = s at *
    generalize I.cos (env "a" + env "b" * t) = k at *
    field_simp
    linear_combination -A * B * ((1 - 2 * s ^ 2) * hm + 2 * env "m" * h6)
  · exact ⟨⟨hv.1, by simpa using L.pow.shift_defined _ _ 1 hv.2⟩, mul_ne_zero (mul_ne_zero b0 g0) m0⟩

theorem rubi04_07_04Rule011TwoSinPowersClosedFormAtWrittenDivisor_holds_real : rubi04_07_04Rule011TwoSinPowersClosedFormAtWrittenDivisor.HoldsForAllExponents .real := rubi04_07_04Rule011TwoSinPowersClosedFormAtWrittenDivisor_holds_of_laws InterpretationLaws.real

theorem rubi04_07_04Rule011TwoSinPowersClosedFormAtWrittenDivisor_holds_complex : rubi04_07_04Rule011TwoSinPowersClosedFormAtWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule011TwoSinPowersClosedFormAtWrittenDivisor_holds_of_laws InterpretationLaws.complex


/-- The written primitive uses its balance and its actual scalar divisor. -/
def rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedFormAtWrittenDivisor : CalculusRule := { rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedForm with
  id := "integration.rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedFormAtWrittenDivisor"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:34"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 2),
    .eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

private theorem rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedFormAtWrittenDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedFormAtWrittenDivisor.conditions
      rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedFormAtWrittenDivisor.body rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedFormAtWrittenDivisor.result := by
  intro env hcs t hF
  simp [rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedFormAtWrittenDivisor, rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, he3, hn2⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.cos (a + b * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.sin (a + b * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * I.cos (a + b * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => f * I.sin (a + b * v))
    hd2.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hbc.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).congr_deriv ?_
  have hp1 : P.pow (e * I.cos (a + b * t)) (m + 1) = P.pow (e * I.cos (a + b * t)) m *
    (e * I.cos (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * I.sin (a + b * t)) (n + 1) = P.pow (f * I.sin (a + b * t)) n *
    (f * I.sin (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := hn1
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.cos (a + b * t)) (m + 1) = W1 at *
  generalize P.pow (f * I.sin (a + b * t)) (n + 1) = W2 at *
  generalize P.pow (e * I.cos (a + b * t)) m = W3 at *
  generalize P.pow (f * I.sin (a + b * t)) n = W4 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W5 at *
  have hsc5 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc7 := fc.sq (c + d * t)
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
  generalize hw1 : m + p + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedFormAtWrittenDivisor_holds_real : rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedFormAtWrittenDivisor.HoldsForAllExponents .real :=
  rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedFormAtWrittenDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedFormAtWrittenDivisor_holds_complex : rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedFormAtWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule036CosPowerTimesTwoSinPowersClosedFormAtWrittenDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
