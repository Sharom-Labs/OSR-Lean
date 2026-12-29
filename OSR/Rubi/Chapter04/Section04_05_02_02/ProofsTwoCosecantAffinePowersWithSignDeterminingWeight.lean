module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Two affine cosecant powers with a sign-determining weight

The affine transfers use the same sine multiplier. The source's weighted
cosecant power may force that multiplier positive, independently of whether
the two affine functions are proportional.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem transfer_cosecant_affine {v a b q : ℝ} (hv : v ≠ 0)
    (h : RealPowerIsDefined (a + b * v⁻¹) q) (hs : (∃ k : ℤ, q = k) ∨ 0 < v) :
    RealPowerIsDefined (b + a * v) q ∧ (a + b * v⁻¹) ^ q = (v ^ q)⁻¹ * (b + a * v) ^ q := by
  have he : a + b * v⁻¹ = v⁻¹ * (b + a * v) := by field_simp [hv]; ring
  have hh : RealPowerIsDefined (v⁻¹ * (b + a * v)) q := he ▸ h
  obtain ⟨hd, heq⟩ := hh.const_mul (hs.imp id inv_pos.2)
  have hinv : v⁻¹ ^ q = (v ^ q)⁻¹ := by
    rcases hs with ⟨k, rfl⟩ | hp
    · simp only [Real.rpow_intCast, inv_zpow]
    · exact Real.inv_rpow hp.le _
  exact ⟨hd, by rw [he, heq, hinv]⟩

private theorem defined_added_orders {v m n : ℝ}
    (hm : RealPowerIsDefined v m) (hn : RealPowerIsDefined v n) : RealPowerIsDefined v (m + n) := by
  by_cases hv : 0 < v
  · exact .inl hv
  obtain ⟨j, rfl⟩ := hm.exists_int_of_not_pos hv
  obtain ⟨k, rfl⟩ := hn.exists_int_of_not_pos hv
  exact .inr ⟨hm.ne_zero, j + k, by push_cast; ring⟩

private theorem transfer_two_cosecant_affine {v g a b c d m n p : ℝ} (hv : v ≠ 0)
    (hw : RealPowerIsDefined (g * v⁻¹) p) (hm : RealPowerIsDefined (a + b * v⁻¹) m)
    (hn : RealPowerIsDefined (c + d * v⁻¹) n)
    (hs : ((∃ i : ℤ, m = i) ∧ (∃ j : ℤ, n = j)) ∨ (0 < g ∧ 0 < v)) :
    RealPowerIsDefined (g * v⁻¹) (m + n + p) ∧ RealPowerIsDefined (b + a * v) m ∧
      RealPowerIsDefined (d + c * v) n ∧ RealPowerIsDefined g (m + n) ∧
      (g ^ (m + n))⁻¹ * ((g * v⁻¹) ^ (m + n + p) * (b + a * v) ^ m * (d + c * v) ^ n) =
        (g * v⁻¹) ^ p * (a + b * v⁻¹) ^ m * (c + d * v⁻¹) ^ n := by
  obtain ⟨dm, em⟩ := transfer_cosecant_affine hv hm (hs.imp And.left And.right)
  obtain ⟨dn, en⟩ := transfer_cosecant_affine hv hn (hs.imp And.right And.right)
  let u := g * v⁻¹
  have hg : g ≠ 0 := left_ne_zero_of_mul hw.ne_zero
  have dg : RealPowerIsDefined g (m + n) := by
    rcases hs with ⟨⟨i, rfl⟩, j, rfl⟩ | hp
    · exact defined_added_orders (.of_int_exponent hg i) (.of_int_exponent hg j)
    · exact .inl hp.1
  have dv (q : ℝ) (hq : (∃ j : ℤ, q = j) ∨ 0 < v) : RealPowerIsDefined v q := hq.elim
    (fun ⟨j, hj⟩ => hj ▸ .of_int_exponent hv j) .inl
  have dvm := dv m (hs.imp And.left And.right)
  have dvn := dv n (hs.imp And.right And.right)
  have du : RealPowerIsDefined u (m + n) ∧ u ^ (m + n) = g ^ (m + n) * (v ^ (m + n))⁻¹ := by
    rcases hs with ⟨⟨i, rfl⟩, j, rfl⟩ | hp
    · rw [show (i : ℝ) + j = ((i + j : ℤ) : ℝ) by push_cast; ring]
      exact ⟨.of_int_exponent hw.ne_zero _, by simp only [u, Real.rpow_intCast, mul_zpow, inv_zpow]⟩
    · exact ⟨.inl (mul_pos hp.1 (inv_pos.2 hp.2)), by
        rw [show u = g * v⁻¹ from rfl, Real.mul_rpow hp.1.le (inv_nonneg.2 hp.2.le), Real.inv_rpow hp.2.le]⟩
  refine ⟨defined_added_orders du.1 hw, dm, dn, dg, ?_⟩
  change (g ^ (m + n))⁻¹ * (u ^ (m + n + p) * _ * _) = u ^ p * _ * _
  rw [du.1.add hw, du.2, dvm.add dvn, em, en]
  field_simp [dg.pow_ne, dvm.pow_ne, dvn.pow_ne] <;> ring

/-- The combined weight does not use an affine discriminant. -/
def rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingWithSignDeterminingWeight : CalculusRule :=
  { rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingWithSignDeterminingWeight"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.2 (g sec)^p (a+b sec)^m (c+d sec)^n:39"
    conditions := [.or (.int (.var "m")) (.gt (.var "g") (.int 0)), .or (.int (.var "n")) (.gt (.var "g") (.int 0)),
      .or (.int (.var "m")) (.nint (.var "p")), .or (.int (.var "n")) (.nint (.var "p"))] }

def rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingWithSignDeterminingWeight.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingWithSignDeterminingWeight_holds_real :
    rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingWithSignDeterminingWeight.HoldsForAllExponentsWithHeads
      rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingWithSignDeterminingWeight.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingWithSignDeterminingWeight.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingWithSignDeterminingWeight,
    rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
  read_rule
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    RealFunctions.csc, one_div, Real.rpow_neg_one, Int.cast_neg, Int.cast_one, one_mul] at hc hF ⊢
  obtain ⟨⟨hs, hp⟩, ⟨_, hm⟩⟩ := hF.1
  have hchart : ((∃ i : ℤ, env "m" = i) ∧ (∃ j : ℤ, env "n" = j)) ∨
      (0 < env "g" ∧ 0 < Real.sin (env "e" + env "f" * x)) := by
    by_cases h : (∃ i : ℤ, env "m" = i) ∧ (∃ j : ℤ, env "n" = j)
    · exact .inl h
    · have gpos : 0 < env "g" := by tauto
      have pint : ¬ ∃ j : ℤ, env "p" = j := by tauto
      exact .inr ⟨gpos, inv_pos.1 (pos_of_mul_pos_right (hp.pos pint) gpos.le)⟩
  obtain ⟨hw, h₁, h₂, h₃, hval⟩ := transfer_two_cosecant_affine hs hp hm hF.2.2 hchart
  exact ⟨⟨⟨⟨hs, .inr hw⟩, h₁⟩, h₂⟩, ⟨.inr h₃, h₃.pow_ne⟩, hval⟩

private theorem half_not_integer : ¬ ∃ k : ℤ, (1 : ℝ) / 2 = k := by
  rintro ⟨k, hk⟩
  have hl : 0 < (k : ℝ) := by rw [← hk]; norm_num
  have hu : (k : ℝ) < 1 := by rw [← hk]; norm_num
  have hl' : 0 < k := by exact_mod_cast hl
  have hu' : k < 1 := by exact_mod_cast hu
  omega

set_option linter.unusedSimpArgs false in
theorem rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingWithSignDeterminingWeight_instance_real :
    let r := rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingWithSignDeterminingWeight
    let env : String → ℝ := fun s => if s = "x" then 0 else if s = "e" then Real.pi / 6 else
      if s = "m" ∨ s = "n" ∨ s = "p" then 1/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewritingWithSignDeterminingWeight,
    rubi04_05_02_02Rule039CscPowerTimesTwoPowersOfLinearInCscRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Real.sin_pi_div_six, RealFunctions.csc, half_not_integer]

end OSR.Rubi
