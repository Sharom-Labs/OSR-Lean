module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedNestedPower
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealArbitraryScaleSplit
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealPowers

@[expose] public section

/-! # Integral outer orders of trigonometric powers with a multiplier -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The split order only needs to have a value when both bases are positive. -/
def rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingOnPositiveNestedChart : CalculusRule :=
  { rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected with
    id := "integration.rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingOnPositiveNestedChart"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:47"
    conditions := [.defined (.fn "k" (.args [(.var "n")])),
    .gt (.var "c") (.int 0),
    .or (.nint (.var "p")) (.nint (.var "m")),
    .or (.nint (.var "p")) (.ge (.app2 .mul (.var "b") (.var "d")) (.int 0)),
    .or (.nint (.var "p")) (.or (.ge (.int 0) (.var "a")) (.ge (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int 2))))] }

def rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingOnPositiveNestedChart.heads : List HeadSemantics := []

private theorem inner_pos_of_weight {a b d s m : ℝ} (hs : s ≠ 0) (hs₁ : |s| ≤ 1)
    (hd : d * s⁻¹ ≠ 0) (hb : 0 ≤ b*d) (ha : a ≤ |b|)
    (hm : ¬ ∃ j : ℤ, m = j) (hw : PowerExtension.real.powDefined (a + b*s⁻¹) m) :
    0 < d*s⁻¹ := by
  by_contra! hn
  have hneg := lt_of_le_of_ne hn hd
  have h := hw.elim id fun h => (hm h.2).elim
  have hbd : 0 ≤ (b*s⁻¹)*(d*s⁻¹) := by
    rw [show (b*s⁻¹)*(d*s⁻¹) = (b*d)*(s⁻¹)^2 by ring]
    exact mul_nonneg hb (sq_nonneg _)
  have hbs : b*s⁻¹ ≤ 0 := nonpos_of_mul_nonneg_right (by simpa only [mul_comm] using hbd) hneg
  have hmag : |b| ≤ |b*s⁻¹| := by
    rw [abs_mul, abs_inv]
    exact le_mul_of_one_le_right (abs_nonneg _) ((one_le_inv₀ (abs_pos.mpr hs)).2 hs₁)
  rw [abs_of_nonpos hbs] at hmag
  linarith

private theorem positive_nested_factor {c u p n k : ℝ} (hc : 0 < c) (hu : 0 < u) :
    0 < c * u ^ p ∧ 0 < u ^ (p*(n-k)) ∧
    c ^ k * (c * u ^ p) ^ (n-k) * (u ^ (p*(n-k)))⁻¹ = c ^ n ∧
    (c * u ^ p) ^ n = c ^ n * u ^ (n*p) := by
  have up := Real.rpow_pos_of_pos hu p
  have h := real_scale_split_of_positive_or_integral (m := n) (k := k) (.inl ⟨hc, up⟩) (.inl (mul_pos hc up))
  refine ⟨mul_pos hc up, Real.rpow_pos_of_pos hu _, ?_, ?_⟩
  · rw [Real.rpow_mul hu.le]; exact h.2.2.2.2.2.1
  · rw [mul_comm n p, Real.rpow_mul hu.le]; exact h.2.2.2.2.2.2

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 400000 in
theorem rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingOnPositiveNestedChart_holds_real :
    rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingOnPositiveNestedChart.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingOnPositiveNestedChart.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingOnPositiveNestedChart.heads], fun E _ => ?_⟩
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingOnPositiveNestedChart] at hc
  obtain ⟨dk, hc, hm, hbd, ha⟩ := hc
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers, true_and] at dk

  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingOnPositiveNestedChart] at hF
    slope_values [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected] at hF
    let v := env "e" + env "f" * x
    let u := env "d" * (Real.sin v)⁻¹
    have hd : PowerExtension.real.powDefined u (env "p") := by
      simpa only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, RealFunctions.csc, one_div,
        pow_defined_iff_real, real_pow_defined_iff, RealPowerIsDefined] using hF.2.1.2
    have hu : 0 < u := by
      by_cases hp : ∃ j : ℤ, env "p" = j
      · have hpa := ha.resolve_left (not_not_intro hp)
        have hA : env "a" ≤ |env "b"| := by
          rcases hpa with h | h
          · exact le_trans (h.elim le_of_lt fun e => e.ge) (abs_nonneg _)
          · have h' : (env "a")^2 ≤ (env "b")^2 := h.elim le_of_lt fun e => e.ge
            exact le_trans (le_abs_self _) (sq_le_sq.1 h')
        apply inner_pos_of_weight (s := Real.sin v) hF.1.1 (Real.abs_sin_le_one _)
          (base_ne_zero_of_pow_defined hd) ((hbd.resolve_left (not_not_intro hp)).elim le_of_lt fun e => e.ge)
          (ha := hA) (hm.resolve_left (not_not_intro hp))
        simpa only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, RealFunctions.csc, one_div,
        pow_defined_iff_real, real_pow_defined_iff, RealPowerIsDefined] using hF.1.2
      · exact hd.elim id fun h => (hp h.2).elim
    exact And.intro hF (And.intro hu (positive_nested_factor (p := env "p") (n := env "n")
      (k := E.fn "k" [env "n"]) hc hu))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingOnPositiveNestedChart]
  slope_values [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected]
  obtain ⟨hF, hu, hcu, hpn, hratio, hprod⟩ := near.self_of_nhds
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, RealFunctions.csc, one_div,
    pow_defined_iff_real, realWithHeads_pow, neg_mul, one_mul, ← sub_eq_add_neg] at hF ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨hF.1, hF.2.1.1, .inl hu⟩
  · exact ⟨⟨⟨dk, .inl hc⟩, hF.2.1, dk, .inl hcu⟩, ⟨hF.2.1.1, dk, .inl hu⟩, hpn.ne'⟩
  · exact (hasDerivAt_const t ((env "c") ^ (env "n"))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, h, _⟩ => h)
  · rw [hratio, hprod]
    ring

/-- An even inner order, fractional outer order and fractional split on the positive source. -/
theorem rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingOnPositiveNestedChart_instance :
    let r := rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingOnPositiveNestedChart
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 6 else if s = "a" then -1
      else if s = "p" then 2 else if s = "m" then 1/2 else if s = "n" then 3/4 else 1
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1/2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ h ∈ r.conditions, ConditionHoldsWithPowers I P env h) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hn : ¬ ∃ j : ℤ, (1/2 : ℝ) = j := by
    rintro ⟨j, hj⟩
    have hj' : (1 : ℝ) = ((2*j : ℤ) : ℝ) := by push_cast; linarith
    exact (show (1 : ℤ) ≠ 2*j by omega) (by exact_mod_cast hj')
  norm_num [rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingOnPositiveNestedChart, rubi04_05_02_01Rule048PowerOfLinearInCscTimesCscPowerRewritingNondegenerateCorrected,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff,
    PowerExtension.realWithHeads, PowerExtension.real, RealFunctions.csc, Real.sin_pi_div_six, hn, Real.rpow_two]

end OSR.Rubi
