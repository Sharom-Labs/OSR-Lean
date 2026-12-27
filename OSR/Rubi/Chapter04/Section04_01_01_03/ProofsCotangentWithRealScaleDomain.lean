module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRule029
import OSR.Rubi.Chapter04.Section04_01_01_03.ProofsRule029CotPowerTimesPowerOfLinearInSinRewriting
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Real reciprocal trigonometric powers with a positive scale -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem scaled_reciprocal_factor {g u v : ℝ} (hg : 0 < g) (hu : 0 < u) (hv : 0 < v)
    (h : v * u = g * g) (p K : ℝ) :
    g ^ (2 * K) * v ^ (p + -1 * K) * u ^ (p + -1 * K) = (g * g) ^ p := by
  rw [mul_assoc, ← Real.mul_rpow hv.le hu.le, h,
    show g ^ (2 * K) = (g * g) ^ K by
      rw [Real.mul_rpow hg.le hg.le, ← Real.rpow_add hg]; congr 1; ring,
    ← Real.rpow_add (mul_pos hg hg)]
  congr 1
  ring

private theorem scaled_reciprocal_value {g u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h : v * u = g * g) (p : ℝ) : (g * g) ^ p * (v ^ p)⁻¹ = u ^ p := by
  rw [← h, Real.mul_rpow hv.le hu.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hv p)]

/-- The written reciprocal factor allows arbitrary splits at nonintegral order and positive scale. -/
def rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain : CalculusRule := { rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewriting with
    id := "integration.rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.3 (g tan)^p (a+b sin)^m:28"
    conditions := [.defined (.fn "k" (.args [(.var "p")])),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.gt (.var "g") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.var "p"))] }

noncomputable def rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
private theorem rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain_positive (E : HeadInterpretation ℝ) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      [.defined (.fn "k" (.args [.var "p"])), .gt (.var "g") (.int 0), .nint (.var "p")]
      rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain.body rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain.result rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain.integrals := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  simp only [AllConditionsHold, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, imp_false, forall_const, true_and, and_true] at hc
  obtain ⟨hdK, hg, hp⟩ := hc
  replace hdK := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2 hdK
  replace hg := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2 hg
  replace hp := (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2 hp
  have hg₀ : 0 < env "g" := by simpa [I, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hg.2.2
  have hdk : I.ext.fnDefined "k" [env "p"] := hdK.2
  have hn : ¬ ∃ j : ℤ, env "p" = j := fun ⟨j, hj⟩ => hp.2 ⟨j, (I.toInt?_eq _ _).2 hj⟩
  have near := hN.mono fun x hx => by
    slope_values [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain] at hx
    slope_values [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewriting] at hx
    let z := env "e" + env "f" * x
    let u := env "g" * I.fn .cot z
    let v := env "g" * I.tan z
    have hu : 0 < u := RealRule.pos_of_not_int hn hx.1.2
    have hs : I.sin z ≠ 0 := L.fn.cot_ne _ hx.1.1
    have hc : I.cos z ≠ 0 := by
      intro hc
      have hn := ne_of_gt hu
      dsimp [u] at hn
      rw [L.fn.cot_eq, hc, zero_mul, mul_zero] at hn
      exact hn rfl
    have hsq : v * u = env "g" * env "g" := by
      dsimp only [v, u]
      rw [L.fn.cot_eq, L.fn.tan_eq]
      change (env "g" * (I.sin z * (I.cos z)⁻¹)) *
        (env "g" * (I.cos z * (I.sin z)⁻¹)) = _
      field_simp
    have hv : 0 < v := pos_of_mul_pos_left (hsq ▸ mul_pos hg₀ hg₀) hu.le
    have hV : P.powDefined v (env "p") := .inl hv
    have hUe : P.powDefined u (env "p" + -1 * I.ext.fn "k" [env "p"]) := .inl hu
    have hVe : P.powDefined v (env "p" + -1 * I.ext.fn "k" [env "p"]) := .inl hv
    have hG : P.powDefined (env "g") (2 * I.ext.fn "k" [env "p"]) := .inl hg₀
    have hfac := scaled_reciprocal_factor hg₀ hu hv hsq (env "p") (I.ext.fn "k" [env "p"])
    rw [mul_right_comm] at hfac
    have hval := scaled_reciprocal_value hu hv hsq (env "p")
    exact And.intro (And.intro hx (L.fn.tan_of _ hc)) (And.intro hV (And.intro hUe (And.intro hVe (And.intro hG (And.intro (L.pow_ne hV) (And.intro hfac hval))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain]
  slope_values [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewriting]
  obtain ⟨hx, hV, hUe, hVe, hG, hv₀, hfac, hval⟩ := near.self_of_nhds
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t ((env "g" * env "g") ^ env "p")).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, hf, _⟩ => hf)
  · let z := env "e" + env "f" * t
    let A := (env "a" + env "b" * I.sin z) ^ env "m"
    let U := env "g" * I.fn .cot z
    let V := env "g" * I.tan z
    let K := I.ext.fn "k" [env "p"]
    change env "g" ^ (2 * K) * U ^ (env "p" + -1 * K) * V ^ (env "p" + -1 * K) *
      (A * (V ^ env "p")⁻¹) = U ^ env "p" * A
    change env "g" ^ (2 * K) * U ^ (env "p" + -1 * K) * V ^ (env "p" + -1 * K) = _ at hfac
    change (env "g" * env "g") ^ env "p" * (V ^ env "p")⁻¹ = U ^ env "p" at hval
    rw [hfac]
    linear_combination A * hval

theorem rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain.heads rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain .real := by
  refine ⟨by simp [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain.heads, AllHeadsHaveMeaning], fun E hE env hc => ?_⟩
  simp only [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    ConditionHoldsWithPowers] at hc
  obtain ⟨hd, h₁, h₂⟩ := hc
  by_cases hi : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env (.int (.fn "k" (.args [.var "p"])))
  · exact (rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewriting_holds_real.2 E (by simpa [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewriting.heads, rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain.heads] using hE)) env
      (by simpa [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewriting] using hi)
  · exact rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain_positive E env (by simpa only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] using ⟨hd, h₁.resolve_left hi, h₂.resolve_left hi⟩)

/-- The positive-scale chart permits both p and k(p) to be one half. -/
theorem rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain_instance :
    let r := rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain
    let env : String → ℝ := fun s =>
      if s = "e" then Real.pi / 4 else if s = "p" then 1 / 2 else if s = "b" || s = "f" then 0 else 1
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers I P (Function.update env "x" x) r.body := by
  have hs : 0 < Real.sqrt 2 / 2 := by positivity
  have hn : ¬ ∃ j : ℤ, (2 : ℝ)⁻¹ = j := by
    rintro ⟨j, h⟩
    rw [← one_div] at h
    have h₀ : (0 : ℤ) < j := by exact_mod_cast (show (0 : ℝ) < j by linarith)
    have h₁ : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
    omega
  have hc : Real.cot (Real.pi / 4) = 1 := by
    have h := InterpretationLaws.real.fn.cot_eq (Real.pi / 4)
    change Real.cot (Real.pi / 4) = Real.cos (Real.pi / 4) * (Real.sin (Real.pi / 4))⁻¹ at h
    rw [h, Real.sin_pi_div_four, Real.cos_pi_div_four, mul_inv_cancel₀ hs.ne']
  simp [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingWithRealScaleDomain,
    rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewriting,
    intValue?_eq_some_iff, hn, not_exists.mp hn, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, hc, Real.sin_pi_div_four, hs.ne']

end OSR.Rubi
