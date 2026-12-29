module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules001To017OfTwoPowersOfSinOrCos
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules018To033OfTwoPowersOfSinOrCos
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Real double-angle splits at the written powers

For nonintegral double-angle order, the source forces the half-angle factors
into the same sign. One nonintegral source weight fixes their common sign;
the written scale powers enforce the signs of their own bases independently.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem double_angle_power_split {u v e f m n p : ℝ}
    (he : RealPowerIsDefined e p) (hf : RealPowerIsDefined f p)
    (hm : RealPowerIsDefined (e * u) m) (hn : RealPowerIsDefined (f * v) n)
    (hp : RealPowerIsDefined (2 * (u * v)) p)
    (hchart : (∃ k : ℤ, p = k) ∨ (¬ ∃ k : ℤ, m = k) ∨ (¬ ∃ k : ℤ, n = k)) :
    RealPowerIsDefined (e * u) (m + p) ∧ RealPowerIsDefined (f * v) (n + p) ∧
      2 ^ p * (e ^ p * f ^ p)⁻¹ * ((e * u) ^ (m + p) * (f * v) ^ (n + p)) =
        ((e * u) ^ m * (f * v) ^ n) * (2 * (u * v)) ^ p := by
  have h2 : RealPowerIsDefined 2 p := .inl (by norm_num)
  have part {a b : ℝ} (ha : RealPowerIsDefined a p) (hb : RealPowerIsDefined b p)
      (hh : (∃ k : ℤ, p = k) ∨ (0 < a ∧ 0 < b)) :
      RealPowerIsDefined (a * b) p ∧ (a * b) ^ p = a ^ p * b ^ p := by
    rcases hh with ⟨k, rfl⟩ | ⟨ha', hb'⟩
    · exact ⟨.of_int_exponent (mul_ne_zero ha.ne_zero hb.ne_zero) k, by
        simp only [Real.rpow_intCast, mul_zpow]⟩
    · exact ⟨.inl (mul_pos ha' hb'), Real.mul_rpow ha'.le hb'.le⟩
  have H : (∃ k : ℤ, p = k) ∨ (0 < e ∧ 0 < f ∧ 0 < u ∧ 0 < v) := by
    apply or_iff_not_imp_left.2
    intro hpi
    have epos := he.pos hpi
    have fpos := hf.pos hpi
    have uv : 0 < u * v := pos_of_mul_pos_right (hp.pos hpi) (by norm_num)
    rcases hchart.resolve_left hpi with hmi | hni
    · have hu : 0 < u := pos_of_mul_pos_right (hm.pos hmi) epos.le
      exact ⟨epos, fpos, hu, pos_of_mul_pos_right uv hu.le⟩
    · have hv : 0 < v := pos_of_mul_pos_right (hn.pos hni) fpos.le
      exact ⟨epos, fpos, pos_of_mul_pos_left uv hv.le, hv⟩
  have hu : RealPowerIsDefined u p := H.elim
    (fun ⟨k, hk⟩ => hk ▸ .of_int_exponent (right_ne_zero_of_mul hm.ne_zero) k) (fun h => .inl h.2.2.1)
  have hv : RealPowerIsDefined v p := H.elim
    (fun ⟨k, hk⟩ => hk ▸ .of_int_exponent (right_ne_zero_of_mul hn.ne_zero) k) (fun h => .inl h.2.2.2)
  obtain ⟨de, ee⟩ := part he hu (H.imp id fun h => ⟨h.1, h.2.2.1⟩)
  obtain ⟨df, ef⟩ := part hf hv (H.imp id fun h => ⟨h.2.1, h.2.2.2⟩)
  obtain ⟨duv, euv⟩ := part hu hv (H.imp id fun h => h.2.2)
  have htwo := (part h2 duv (H.imp id fun h => ⟨by norm_num, mul_pos h.2.2.1 h.2.2.2⟩)).2
  refine ⟨?_, ?_, ?_⟩
  · exact H.elim (fun ⟨k, hk⟩ => hk ▸ by simpa using hm.sub_int (-k)) (fun h => .inl (mul_pos h.1 h.2.2.1))
  · exact H.elim (fun ⟨k, hk⟩ => hk ▸ by simpa using hn.sub_int (-k)) (fun h => .inl (mul_pos h.2.1 h.2.2.2))
  · rw [hm.add de, hn.add df, ee, ef, htwo, euv]
    field_simp [he.pow_ne, hf.pow_ne]

/-- The written double-angle split when an existing source weight determines the sign. -/
def rubi04_07_04Rule006CosPowerTimesSinPowerRewritingWithSignDeterminingWeights : CalculusRule :=
  { rubi04_07_04Rule006CosPowerTimesSinPowerRewriting with
    id := "integration.rubi04_07_04Rule006CosPowerTimesSinPowerRewritingWithSignDeterminingWeights"
    legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:6"
    description := "Real double-angle power splitting with sign-determining source weights"
    conditions := [.eq (.var "c") (.app2 .mul (.int 2) (.var "a")), .eq (.var "d") (.app2 .mul (.int 2) (.var "b")),
      .or (.int (.var "p")) (.nint (.var "m")), .defined (.pow (.var "e") (.var "p"))] }

def rubi04_07_04Rule006CosPowerTimesSinPowerRewritingWithSignDeterminingWeights.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingWithSignDeterminingWeights_holds_real :
    rubi04_07_04Rule006CosPowerTimesSinPowerRewritingWithSignDeterminingWeights.HoldsForAllExponentsWithHeads rubi04_07_04Rule006CosPowerTimesSinPowerRewritingWithSignDeterminingWeights.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_04Rule006CosPowerTimesSinPowerRewritingWithSignDeterminingWeights.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingWithSignDeterminingWeights, rubi04_07_04Rule006CosPowerTimesSinPowerRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false, Bool.false_and,
    Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_eq_true, false_and, false_or]
  read_rule
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_neg_one, Int.cast_neg, Int.cast_one] at hc hF ⊢
  obtain ⟨hphase, hfreq, hchart, hscale⟩ := hc
  have hangle : env "c" + env "d" * x = 2 * (env "a" + env "b" * x) := by rw [hphase, hfreq]; ring
  have hdouble : ∀ u : ℝ, Real.sin (2 * u) = 2 * (Real.cos u * Real.sin u) := by
    intro u; rw [Real.sin_two_mul]; ring
  rw [hangle, hdouble] at hF ⊢
  have hs : RealPowerIsDefined 1 (env "p") := .inl one_pos
  have hP := hF.2
  have hv := right_ne_zero_of_mul (right_ne_zero_of_mul hP.ne_zero)
  have h := double_angle_power_split hscale hs hF.1
    (show RealPowerIsDefined (1 * _) 0 from .inr ⟨by simpa using hv, 0, by simp⟩) hP
    (hchart.imp id .inl)
  simp only [one_mul, Real.one_rpow, zero_add, Real.rpow_zero, mul_one] at h
  refine ⟨⟨h.1, h.2.1⟩, ⟨.inl (by norm_num), hscale, hscale.pow_ne⟩, ?_⟩
  simpa only [mul_assoc] using h.2.2

/-- The written double-angle split when an existing source weight determines the sign. -/
def rubi04_07_04Rule007TwoSinPowersRewritingWithSignDeterminingWeights : CalculusRule :=
  { rubi04_07_04Rule007TwoSinPowersRewriting with
    id := "integration.rubi04_07_04Rule007TwoSinPowersRewritingWithSignDeterminingWeights"
    legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:7"
    description := "Real double-angle power splitting with sign-determining source weights"
    conditions := [.eq (.var "c") (.app2 .mul (.int 2) (.var "a")), .eq (.var "d") (.app2 .mul (.int 2) (.var "b")),
      .or (.int (.var "p")) (.nint (.var "n")), .defined (.pow (.var "f") (.var "p"))] }

def rubi04_07_04Rule007TwoSinPowersRewritingWithSignDeterminingWeights.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_07_04Rule007TwoSinPowersRewritingWithSignDeterminingWeights_holds_real :
    rubi04_07_04Rule007TwoSinPowersRewritingWithSignDeterminingWeights.HoldsForAllExponentsWithHeads rubi04_07_04Rule007TwoSinPowersRewritingWithSignDeterminingWeights.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_04Rule007TwoSinPowersRewritingWithSignDeterminingWeights.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_04Rule007TwoSinPowersRewritingWithSignDeterminingWeights, rubi04_07_04Rule007TwoSinPowersRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false, Bool.false_and,
    Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_eq_true, false_and, false_or]
  read_rule
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_neg_one, Int.cast_neg, Int.cast_one] at hc hF ⊢
  obtain ⟨hphase, hfreq, hchart, hscale⟩ := hc
  have hangle : env "c" + env "d" * x = 2 * (env "a" + env "b" * x) := by rw [hphase, hfreq]; ring
  have hdouble : ∀ u : ℝ, Real.sin (2 * u) = 2 * (Real.cos u * Real.sin u) := by
    intro u; rw [Real.sin_two_mul]; ring
  rw [hangle, hdouble] at hF ⊢
  have hs : RealPowerIsDefined 1 (env "p") := .inl one_pos
  have hP := hF.2
  have hu := left_ne_zero_of_mul (right_ne_zero_of_mul hP.ne_zero)
  have h := double_angle_power_split hs hscale
    (show RealPowerIsDefined (1 * _) 0 from .inr ⟨by simpa using hu, 0, by simp⟩) hF.1 hP
    (hchart.imp id .inr)
  simp only [one_mul, Real.one_rpow, zero_add, Real.rpow_zero] at h
  refine ⟨⟨h.1, h.2.1⟩, ⟨.inl (by norm_num), hscale, hscale.pow_ne⟩, ?_⟩
  simpa only [mul_assoc] using h.2.2

/-- The written double-angle split when an existing source weight determines the sign. -/
def rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingWithSignDeterminingWeights : CalculusRule :=
  { rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting with
    id := "integration.rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingWithSignDeterminingWeights"
    legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.4 (c trig)^m (d trig)^n:31"
    description := "Real double-angle power splitting with sign-determining source weights"
    conditions := [.eq (.var "c") (.app2 .mul (.int 2) (.var "a")), .eq (.var "d") (.app2 .mul (.int 2) (.var "b")),
      .or (.int (.var "p")) (.or (.nint (.var "m")) (.nint (.var "n"))), .defined (.pow (.var "e") (.var "p")), .defined (.pow (.var "f") (.var "p"))] }

def rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingWithSignDeterminingWeights.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingWithSignDeterminingWeights_holds_real :
    rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingWithSignDeterminingWeights.HoldsForAllExponentsWithHeads rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingWithSignDeterminingWeights.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingWithSignDeterminingWeights.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingWithSignDeterminingWeights, rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false, Bool.false_and,
    Bool.and_false, Bool.true_and, Bool.and_true, Bool.false_eq_true, false_and, false_or]
  read_rule
  simp only [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_neg_one, Int.cast_neg, Int.cast_one] at hc hF ⊢
  obtain ⟨hphase, hfreq, hchart, hscale⟩ := hc
  have hangle : env "c" + env "d" * x = 2 * (env "a" + env "b" * x) := by rw [hphase, hfreq]; ring
  have hdouble : ∀ u : ℝ, Real.sin (2 * u) = 2 * (Real.cos u * Real.sin u) := by
    intro u; rw [Real.sin_two_mul]; ring
  rw [hangle, hdouble] at hF ⊢
  have hs : RealPowerIsDefined 1 (env "p") := .inl one_pos
  have hP := hF.2
  have h := double_angle_power_split hscale.1 hscale.2 hF.1.1 hF.1.2 hP hchart
  refine ⟨⟨h.1, h.2.1⟩, ⟨.inl (by norm_num), ⟨hscale.1, hscale.2⟩, mul_ne_zero hscale.1.pow_ne hscale.2.pow_ne⟩, ?_⟩
  simpa only [mul_assoc] using h.2.2

def signDeterminingExample (s : String) : ℝ :=
  if s = "a" then Real.pi / 4 else if s = "c" then 2 * (Real.pi / 4) else
  if s = "d" then 2 else if s = "x" then 0 else
  if s = "p" ∨ s = "m" ∨ s = "n" then 1 / 2 else 1

private theorem half_not_integer : ¬ ∃ k : ℤ, (1 : ℝ) / 2 = k := by
  rintro ⟨k, hk⟩
  have h₁ : 0 < (k : ℝ) := by rw [← hk]; norm_num
  have h₂ : (k : ℝ) < 1 := by rw [← hk]; norm_num
  have h₃ : 0 < k := by exact_mod_cast h₁
  have h₄ : k < 1 := by exact_mod_cast h₂
  omega

private theorem signDeterminingExample_pos :
    0 < Real.cos (Real.pi / 4) ∧ 0 < Real.sin (Real.pi / 4) ∧ 0 < Real.sin (2 * (Real.pi / 4)) := by
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  exact ⟨by positivity, by positivity, one_pos⟩

theorem rubi04_07_04Rule006CosPowerTimesSinPowerRewritingWithSignDeterminingWeights_instance_real :
    let r := rubi04_07_04Rule006CosPowerTimesSinPowerRewritingWithSignDeterminingWeights
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real signDeterminingExample c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real signDeterminingExample r.body := by
  obtain ⟨hcos, hsin, hdouble⟩ := signDeterminingExample_pos
  norm_num [rubi04_07_04Rule006CosPowerTimesSinPowerRewritingWithSignDeterminingWeights, rubi04_07_04Rule006CosPowerTimesSinPowerRewriting,
    signDeterminingExample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    hcos, hsin, hdouble, half_not_integer]

theorem rubi04_07_04Rule007TwoSinPowersRewritingWithSignDeterminingWeights_instance_real :
    let r := rubi04_07_04Rule007TwoSinPowersRewritingWithSignDeterminingWeights
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real signDeterminingExample c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real signDeterminingExample r.body := by
  obtain ⟨hcos, hsin, hdouble⟩ := signDeterminingExample_pos
  norm_num [rubi04_07_04Rule007TwoSinPowersRewritingWithSignDeterminingWeights, rubi04_07_04Rule007TwoSinPowersRewriting,
    signDeterminingExample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    hcos, hsin, hdouble, half_not_integer]

theorem rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingWithSignDeterminingWeights_instance_real :
    let r := rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingWithSignDeterminingWeights
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real signDeterminingExample c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real signDeterminingExample r.body := by
  obtain ⟨hcos, hsin, hdouble⟩ := signDeterminingExample_pos
  norm_num [rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewritingWithSignDeterminingWeights, rubi04_07_04Rule033CosPowerTimesTwoSinPowersRewriting,
    signDeterminingExample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    hcos, hsin, hdouble, half_not_integer]

end OSR.Rubi
