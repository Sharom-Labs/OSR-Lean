module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules034To046WithPowersOfLinearInCsc
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Transfer of three affine cosecant powers on the source domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The source forces a positive sine coordinate, so its two remaining orders can be fractional. -/
def rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingOnPositiveSource : CalculusRule := { rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewriting with
  id := "integration.rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingOnPositiveSource"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.3.1 (a+b sec)^m (d sec)^n (A+B sec):45"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .int (.var "m"),
    .or (.nint (.var "n")) (.nint (.var "p")),
    .or (.nint (.var "n")) (.ge (.var "B") (.int 0)),
    .or (.nint (.var "n")) (.ge (.var "B") (.var "A")),
    .or (.ge (.var "d") (.int 0)) (.nint (.var "p")),
    .or (.ge (.var "d") (.int 0)) (.ge (.var "B") (.int 0)),
    .or (.ge (.var "d") (.int 0)) (.ge (.var "B") (.var "A"))] }

private theorem scale_power {u s p : ℝ} (hs : 0 < s) (hu : PowerExtension.real.powDefined u p) :
    PowerExtension.real.powDefined (u * s) p ∧ (u * s) ^ p = u ^ p * s ^ p := by
  rcases hu with hu | ⟨hu, j, rfl⟩
  · exact ⟨.inl (mul_pos hu hs), Real.mul_rpow hu.le hs.le⟩
  · exact ⟨.inr ⟨mul_ne_zero hu hs.ne', j, rfl⟩, by simp [Real.rpow_intCast, mul_zpow]⟩

private theorem shift_power {u n : ℝ} (m : ℤ) (hu : PowerExtension.real.powDefined u n) :
    PowerExtension.real.powDefined u (n - m) ∧ u ^ (n - (m : ℝ)) = u ^ n / u ^ (m : ℝ) := by
  rcases hu with hu | ⟨hu, j, rfl⟩
  · refine ⟨.inl hu, ?_⟩
    exact Real.rpow_sub hu _ _
  · rw [← Int.cast_sub]
    exact ⟨.inr ⟨hu, j-m, rfl⟩, by rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, zpow_sub₀ hu]⟩

/-- A positive fractional affine factor excludes negative values of the sine coordinate. -/
private theorem pos_sine_of_affine {s c d n : ℝ} (h₁ : -1 ≤ s) (hs : s ≠ 0)
    (hd : 0 ≤ d) (hdc : c ≤ d) (hn : ¬ ∃ j : ℤ, n = j)
    (hu : PowerExtension.real.powDefined (c + d * s⁻¹) n) : 0 < s := by
  by_contra! hs'
  have hneg : s < 0 := lt_of_le_of_ne hs' hs
  have hp : 0 < c + d * s⁻¹ := hu.elim id fun h => (hn h.2).elim
  have h := mul_neg_of_pos_of_neg hp hneg
  rw [add_mul, mul_assoc, inv_mul_cancel₀ hs, mul_one] at h
  nlinarith [mul_nonneg hd (show 0 ≤ 1 + s by linarith), mul_nonneg (sub_nonneg.mpr hdc) (neg_nonneg.mpr hs')]

theorem rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingOnPositiveSource_holds_real : rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingOnPositiveSource.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingOnPositiveSource, rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg,
    pow_eq_zero_iff] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "A" = A, env "B" = B, env "p" = p at *
  obtain ⟨h1, h2, ⟨m, rfl⟩, hp₁, hB₁, hBA₁, hp₂, hB₂, hBA₂⟩ := hc
  obtain ⟨⟨⟨hs, u0⟩, -, v0⟩, -, w0⟩ := hF
  have S0 := L.fn.csc_ne _ hs
  have e1 : (2 : ℝ) * (m : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; ring
  have h4 := L.fn.sq (e + f * x)
  simp only [e1, L.pow_int_defined_iff_ne_zero, L.pow_int, L.fn.csc_eq] at u0 v0 w0 ⊢
  have a0 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := by simpa [ha] using h2
    simp [ha, hb] at u0
  have c0 : c ≠ 0 := by
    intro hc
    have hd : d = 0 := by simpa [hc, a0] using h1
    exact (base_ne_zero_of_pow_defined v0) (by simp [hc, hd])
  have h3 : b * d = -(a * c) := by
    refine mul_left_cancel₀ a0 ?_
    linear_combination b * h1 + c * h2
  generalize FieldInterpretation.real.sin (e + f * x) = s at *
  generalize FieldInterpretation.real.cos (e + f * x) = t at *
  have i1 : a + b * s⁻¹ = (b + a * s) * s⁻¹ := by field_simp; ring
  have i2 : c + d * s⁻¹ = (d + c * s) * s⁻¹ := by field_simp; ring
  have i3 : A + B * s⁻¹ = (B + A * s) * s⁻¹ := by field_simp; ring
  rw [i1] at u0 ⊢
  rw [i2] at v0 ⊢
  rw [i3] at w0 ⊢
  replace u0 := left_ne_zero_of_mul u0
  have v0' := left_ne_zero_of_mul (base_ne_zero_of_pow_defined v0)
  have h5 : -(a * c) * t ^ 2 = (b + a * s) * (d + c * s) := by
    linear_combination (-(a * c)) * h4 - h3 - s * h1
  have t0 : t ≠ 0 := by
    rintro rfl
    exact mul_ne_zero u0 v0' (by rw [← h5]; ring)
  have ac := neg_ne_zero.2 (mul_ne_zero a0 c0)
  have hs1 : -1 ≤ s := by nlinarith [sq_nonneg t]
  have sp : 0 < s := by
    by_cases hn : ¬ ∃ j : ℤ, n = j
    · by_cases hd : 0 ≤ d
      · have hab : a-b=0 ∨ a+b=0 := mul_eq_zero.mp (by linear_combination h2)
        have hdc : c ≤ d := by
          rcases hab with hab | hab
          · have h : a * (c+d) = 0 := by linear_combination h1 + c*hab
            have := (mul_eq_zero.mp h).resolve_left a0
            linarith
          · have h : a * (d-c) = 0 := by linear_combination h1 - c*hab
            have := (mul_eq_zero.mp h).resolve_left a0
            linarith
        exact pos_sine_of_affine hs1 S0 hd hdc hn (i2.symm ▸ v0)
      · have nd : ¬ (FieldInterpretation.real.lt 0 d ∨ d = 0) :=
          fun h => hd (h.elim le_of_lt fun e => e.ge)
        exact pos_sine_of_affine hs1 S0 ((hB₂.resolve_left nd).elim le_of_lt fun e => e.ge)
          ((hBA₂.resolve_left nd).elim le_of_lt fun e => e.ge) (hp₂.resolve_left nd) (i3.symm ▸ w0)
    · exact pos_sine_of_affine hs1 S0 ((hB₁.resolve_left hn).elim le_of_lt fun e => e.ge)
        ((hBA₁.resolve_left hn).elim le_of_lt fun e => e.ge) (hp₁.resolve_left hn) (i3.symm ▸ w0)
  have si := inv_pos.mpr sp
  have dv : PowerExtension.real.powDefined (d + c*s) n := by
    have t := (scale_power sp v0).1
    rwa [mul_assoc, inv_mul_cancel₀ S0, mul_one] at t
  have dw : PowerExtension.real.powDefined (B + A*s) p := by
    have t := (scale_power sp w0).1
    rwa [mul_assoc, inv_mul_cancel₀ S0, mul_one] at t
  have vs := (shift_power m dv)
  have sv := (scale_power si dv).2
  have sw := (scale_power si dw).2
  have den : s ^ ((m : ℝ) + n + p) ≠ 0 := (Real.rpow_pos_of_pos sp _).ne'
  refine ⟨⟨⟨⟨t0, ?_⟩, dw⟩, .inl sp, den⟩, ac, ?_⟩
  · simpa only [sub_eq_add_neg, neg_mul, one_mul] using vs.1
  have h6 : (-(a * c)) ^ m * t ^ (2 * m) = (b + a * s) ^ m * (d + c * s) ^ m := by
    rw [zpow_mul, ← mul_zpow, ← mul_zpow, ← h5, zpow_ofNat]
  simp only [real_pow_eq, neg_mul, one_mul, ← sub_eq_add_neg]
  rw [sv, sw, vs.2, Real.rpow_add sp, Real.rpow_add sp, Real.rpow_intCast,
    Real.inv_rpow sp.le, Real.inv_rpow sp.le, mul_zpow, inv_zpow]
  simp only [Real.rpow_intCast]

  have hv := zpow_ne_zero m v0'
  have sm := zpow_ne_zero m S0
  have sn := (Real.rpow_pos_of_pos sp n).ne'
  have spp := (Real.rpow_pos_of_pos sp p).ne'
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, h6]
  generalize (d + c * s) ^ m = V at hv ⊢
  field_simp

/-- Both remaining orders are fractional and both affine factors are positive at x=0. -/
noncomputable def threeCosecantPositiveSourceSample (s : String) : ℝ :=
  if s = "e" then Real.pi / 6 else if s = "A" ∨ s = "b" then -1
  else if s = "n" ∨ s = "p" then 1 / 2 else 1

theorem rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingOnPositiveSource_instance :
    let r := rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingOnPositiveSource
    let env : String → ℝ := threeCosecantPositiveSourceSample
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real env c) ∧
      DefinedWithPowers .real PowerExtension.real (Function.update env "x" 0) r.body := by
  have hn : ¬ ∃ j : ℤ, (1/2 : ℝ) = j := by
    rintro ⟨j, hj⟩
    have hj' : (1 : ℝ) = ((2*j : ℤ) : ℝ) := by push_cast; linarith
    exact (show (1 : ℤ) ≠ 2*j by omega) (by exact_mod_cast hj')
  norm_num [rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewritingOnPositiveSource, rubi04_05_03_01Rule046ThreePowersOfLinearInCscRewriting,
    threeCosecantPositiveSourceSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, RealFunctions.csc, Real.sin_pi_div_six, intValue?_eq_some_iff, hn]
  exact ⟨1, by norm_num⟩



end OSR.Rubi
