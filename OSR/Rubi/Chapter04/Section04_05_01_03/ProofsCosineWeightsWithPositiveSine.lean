module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_03.StatedRules001To007
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Cosecant affine transfers where the source forces positive sine -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- A scale can be transferred if it is positive or the order is integral. -/
private theorem scaled_real_power {u s m : ℝ} (hs : s ≠ 0) (h : RealPowerIsDefined u m)
    (hm : (∃ k : ℤ, m = k) ∨ 0 < s) :
    RealPowerIsDefined s m ∧ RealPowerIsDefined (s * u) m ∧ (s * u) ^ m = s ^ m * u ^ m := by
  by_cases hi : ∃ k : ℤ, m = k
  · obtain ⟨k, rfl⟩ := hi
    exact ⟨.of_int_exponent hs k, .of_int_exponent (mul_ne_zero hs h.ne_zero) k, by
      simp only [Real.rpow_intCast, mul_zpow]⟩
  have hpos := hm.resolve_left hi
  have hu := h.pos hi
  exact ⟨.inl hpos, .inl (mul_pos hpos hu), Real.mul_rpow hpos.le hu.le⟩

private theorem csc_affine_positive_sine {a b e f x m : ℝ}
    (hv0 : Real.sin (e + f * x) ≠ 0)
    (h : RealPowerIsDefined (a + b * (Real.sin (e + f * x))⁻¹) m)
    (hb : (∃ k : ℤ, m = k) ∨ (0 ≤ b ∧ a ≤ b) ∨ (f = 0 ∧ 0 < Real.sin e)) :
    (∃ k : ℤ, m = k) ∨ 0 < Real.sin (e + f * x) := by
  apply or_iff_not_imp_left.2
  intro hm
  rcases hb.resolve_left hm with ⟨hb, ha⟩ | ⟨rfl, he⟩
  · by_contra! hsin
    let v := Real.sin (e + f * x)
    have hlt : v < 0 := lt_of_le_of_ne hsin hv0
    have hv : -1 ≤ v := Real.neg_one_le_sin _
    have hp : 0 < a + b * v⁻¹ := h.pos hm
    have hv' : v⁻¹ ≤ -1 := by
      rw [← one_div]
      apply (div_le_iff_of_neg hlt).2
      linarith
    have := mul_le_mul_of_nonneg_left hv' hb
    linarith
  · simpa using he

private theorem affine_or_constant_chart {M B A F S : Prop}
    (h₁ : (M ∨ B) ∨ F) (h₂ : (M ∨ A) ∨ F) (h₃ : (M ∨ B) ∨ S) (h₄ : (M ∨ A) ∨ S) :
    M ∨ (B ∧ A) ∨ (F ∧ S) := by
  by_cases hm : M
  · exact .inl hm
  by_cases hf : F ∧ S
  · exact .inr (.inr hf)
  by_cases hF : F
  · have hS : ¬ S := fun hs => hf ⟨hF, hs⟩
    exact .inr (.inl ⟨(h₃.resolve_right hS).resolve_left hm, (h₄.resolve_right hS).resolve_left hm⟩)
  · exact .inr (.inl ⟨(h₁.resolve_right hF).resolve_left hm, (h₂.resolve_right hF).resolve_left hm⟩)

/-- At fractional affine order the retained source or constant phase fixes the sine sign. -/
def rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor : CalculusRule :=
  { rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting with
    id := "integration.rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m:1"
    conditions := [.eq (.var "m") (.var "p"), 
      .or (.or (.int (.var "m")) (.ge (.var "b") (.int 0))) (.eq (.var "f") (.int 0)),
      .or (.or (.int (.var "m")) (.ge (.var "b") (.var "a"))) (.eq (.var "f") (.int 0)),
      .or (.or (.int (.var "m")) (.ge (.var "b") (.int 0))) (.gt (.app1 .sin (.var "e")) (.int 0)),
      .or (.or (.int (.var "m")) (.ge (.var "b") (.var "a"))) (.gt (.app1 .sin (.var "e")) (.int 0))] }

set_option linter.unusedSimpArgs false in
theorem rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor_holds_real : rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor, rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
  read_rule
  simp only [FieldInterpretation.real, RealFunctions.csc, Real.cot_eq_cos_div_sin, one_div, div_eq_mul_inv,
    PowerExtension.real, one_mul, Real.rpow_neg_one, Int.cast_neg, Int.cast_one] at hc hF ⊢
  let v := Real.sin (env "e" + env "f" * x)
  let w := Real.cos (env "e" + env "f" * x)
  have hv : v ≠ 0 := hF.2.1
  have ha : RealPowerIsDefined (env "a" + env "b" * v⁻¹) (env "m") := hF.2.2
  have hs : (∃ k : ℤ, env "m" = k) ∨ (0 ≤ env "b" ∧ env "a" ≤ env "b") ∨
      (env "f" = 0 ∧ 0 < Real.sin (env "e")) := by
    have h := affine_or_constant_chart hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
    exact h.imp id (Or.imp (fun ⟨hb, ha⟩ =>
      ⟨hb.elim le_of_lt (fun h => h.ge), ha.elim le_of_lt (fun h => h.ge)⟩) id)
  have hsign := csc_affine_positive_sine hv ha hs
  obtain ⟨hd, hb, he⟩ := scaled_real_power hv ha hsign
  have e : v * (env "a" + env "b" * v⁻¹) = env "b" + env "a" * v := by
    field_simp [hv]; ring
  rw [e] at hb he
  have hcos : RealPowerIsDefined w (env "m") := hc.1.symm ▸ hF.1
  obtain ⟨d, hcot, eq⟩ := scaled_real_power (inv_ne_zero hv) hcos (hsign.imp id (inv_pos.2))
  have cancel : v⁻¹ ^ (env "m") * v ^ (env "m") = 1 := by
    rcases hsign with ⟨k, hk⟩ | hp
    · rw [hk, Real.rpow_intCast, Real.rpow_intCast, inv_zpow, inv_mul_cancel₀ (zpow_ne_zero k hv)]
    · rw [Real.inv_rpow hp.le, inv_mul_cancel₀ hd.pow_ne]
  rw [mul_comm v⁻¹ w] at hcot eq
  refine ⟨⟨⟨hv, hc.1 ▸ hcot⟩, hb⟩, ?_⟩
  change (w * v⁻¹) ^ (env "p") * (env "b" + env "a" * v) ^ (env "m") =
    w ^ (env "p") * (env "a" + env "b" * v⁻¹) ^ (env "m")
  rw [← hc.1, eq, he]
  calc
    _ = (v⁻¹ ^ (env "m") * v ^ (env "m")) *
          (w ^ (env "m") * (env "a" + env "b" * v⁻¹) ^ (env "m")) := by ring
    _ = _ := by rw [cancel, one_mul]

set_option linter.unusedSimpArgs false in
theorem rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor_instance_real :
    let r := rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor
    let env : String → ℝ := fun s => if s = "a" ∨ s = "x" then 0 else if s = "e" then Real.pi / 4 else
      if s = "m" ∨ s = "p" then 1/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  norm_num [rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor, rubi04_05_01_03Rule001CosPowerTimesPowerOfLinearInCscRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, RealFunctions.csc, hsin, hsin.ne', hcos, inv_pos.2 hsin]

/-- At fractional affine order the retained source or constant phase fixes the sine sign. -/
def rubi04_05_01_03Rule002CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor : CalculusRule :=
  { rubi04_05_01_03Rule002CosPowerTimesPowerOfLinearInCscRewriting with
    id := "integration.rubi04_05_01_03Rule002CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.3 (d sin)^n (a+b sec)^m.m:2"
    conditions := [
      .or (.or (.int (.var "m")) (.ge (.var "b") (.int 0))) (.eq (.var "f") (.int 0)),
      .or (.or (.int (.var "m")) (.ge (.var "b") (.var "a"))) (.eq (.var "f") (.int 0)),
      .or (.or (.int (.var "m")) (.ge (.var "b") (.int 0))) (.gt (.app1 .sin (.var "e")) (.int 0)),
      .or (.or (.int (.var "m")) (.ge (.var "b") (.var "a"))) (.gt (.app1 .sin (.var "e")) (.int 0))] }

set_option linter.unusedSimpArgs false in
theorem rubi04_05_01_03Rule002CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor_holds_real : rubi04_05_01_03Rule002CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_03Rule002CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor, rubi04_05_01_03Rule002CosPowerTimesPowerOfLinearInCscRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
  read_rule
  simp only [FieldInterpretation.real, RealFunctions.csc, Real.cot_eq_cos_div_sin, one_div, div_eq_mul_inv,
    PowerExtension.real, one_mul, Real.rpow_neg_one, Int.cast_neg, Int.cast_one] at hc hF ⊢
  let v := Real.sin (env "e" + env "f" * x)
  let w := Real.cos (env "e" + env "f" * x)
  have hv : v ≠ 0 := hF.2.1
  have ha : RealPowerIsDefined (env "a" + env "b" * v⁻¹) (env "m") := hF.2.2
  have hs : (∃ k : ℤ, env "m" = k) ∨ (0 ≤ env "b" ∧ env "a" ≤ env "b") ∨
      (env "f" = 0 ∧ 0 < Real.sin (env "e")) := by
    have h := affine_or_constant_chart hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    exact h.imp id (Or.imp (fun ⟨hb, ha⟩ =>
      ⟨hb.elim le_of_lt (fun h => h.ge), ha.elim le_of_lt (fun h => h.ge)⟩) id)
  have hsign := csc_affine_positive_sine hv ha hs
  obtain ⟨hd, hb, he⟩ := scaled_real_power hv ha hsign
  have e : v * (env "a" + env "b" * v⁻¹) = env "b" + env "a" * v := by
    field_simp [hv]; ring
  rw [e] at hb he
  refine ⟨⟨⟨hF.1, hb⟩, hd, hd.pow_ne⟩, ?_⟩
  change (env "g" * w) ^ (env "p") * (env "b" + env "a" * v) ^ (env "m") * (v ^ (env "m"))⁻¹ =
    (env "g" * w) ^ (env "p") * (env "a" + env "b" * v⁻¹) ^ (env "m")
  rw [he]
  field_simp [hd.pow_ne]

set_option linter.unusedSimpArgs false in
theorem rubi04_05_01_03Rule002CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor_instance_real :
    let r := rubi04_05_01_03Rule002CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor
    let env : String → ℝ := fun s => if s = "a" ∨ s = "x" then 0 else if s = "e" then Real.pi / 4 else
      if s = "m" ∨ s = "p" then 1/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  have hsin : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  norm_num [rubi04_05_01_03Rule002CosPowerTimesPowerOfLinearInCscRewritingWithSignDeterminingAffineFactor, rubi04_05_01_03Rule002CosPowerTimesPowerOfLinearInCscRewriting,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    intValue?_eq_some_iff, RealFunctions.csc, hsin, hsin.ne', hcos, inv_pos.2 hsin]

end OSR.Rubi
