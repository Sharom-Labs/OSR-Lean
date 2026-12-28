module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules011To097
import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRules041To097OfCosPowerByRewriting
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
def rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain : CalculusRule := { rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting with
    id := "integration.rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:93"
    conditions := [.defined (.fn "k" (.args [(.var "p")])),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.gt (.var "g") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.var "p"))] }

noncomputable def rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
private theorem rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain_positive (E : HeadInterpretation ℝ) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      [.defined (.fn "k" (.args [.var "p"])), .gt (.var "g") (.int 0), .nint (.var "p")]
      rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain.body rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain.result rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain.integrals := by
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
    slope_values [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain] at hx
    slope_values [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting] at hx
    let z := env "e" + env "f" * x
    let u := env "g" * I.fn .sec z
    let v := env "g" * I.cos z
    have hu : 0 < u := RealRule.pos_of_not_int hn hx.1.1.2
    have htr : I.cos z ≠ 0 := L.fn.sec_ne _ hx.1.1.1
    have hsq : v * u = env "g" * env "g" := by
      dsimp only [v, u]
      rw [L.fn.sec_eq]
      change (env "g" * I.cos z) * (env "g" * (I.cos z)⁻¹) = _
      field_simp
    have hv : 0 < v := pos_of_mul_pos_left (hsq ▸ mul_pos hg₀ hg₀) hu.le
    have hV : P.powDefined v (env "p") := .inl hv
    have hUe : P.powDefined u (env "p" + -1 * I.ext.fn "k" [env "p"]) := .inl hu
    have hVe : P.powDefined v (env "p" + -1 * I.ext.fn "k" [env "p"]) := .inl hv
    have hG : P.powDefined (env "g") (2 * I.ext.fn "k" [env "p"]) := .inl hg₀
    have hfac := scaled_reciprocal_factor hg₀ hu hv hsq (env "p") (I.ext.fn "k" [env "p"])
    have hval := scaled_reciprocal_value hu hv hsq (env "p")
    exact And.intro hx (And.intro hV (And.intro hUe (And.intro hVe (And.intro hG (And.intro (L.pow_ne hV) (And.intro hfac hval))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain]
  slope_values [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting]
  obtain ⟨hx, hV, hUe, hVe, hG, hv₀, hfac, hval⟩ := near.self_of_nhds
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t ((env "g" * env "g") ^ env "p")).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, hf, _⟩ => hf)
  · let z := env "e" + env "f" * t
    let A := (env "a" + env "b" * I.sin z) ^ env "m"
    let B := (env "c" + env "d" * I.sin z) ^ env "n"
    let U := env "g" * I.fn .sec z
    let V := env "g" * I.cos z
    let K := I.ext.fn "k" [env "p"]
    change env "g" ^ (2 * K) * V ^ (env "p" + -1 * K) * U ^ (env "p" + -1 * K) *
      (A * B * (V ^ env "p")⁻¹) = U ^ env "p" * A * B
    change env "g" ^ (2 * K) * V ^ (env "p" + -1 * K) * U ^ (env "p" + -1 * K) = _ at hfac
    change (env "g" * env "g") ^ env "p" * (V ^ env "p")⁻¹ = U ^ env "p" at hval
    rw [hfac]
    linear_combination A * B * hval

theorem rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain.heads rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain .real := by
  refine ⟨by simp [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain.heads, AllHeadsHaveMeaning], fun E hE env hc => ?_⟩
  simp only [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    ConditionHoldsWithPowers] at hc
  obtain ⟨hd, h₁, h₂⟩ := hc
  by_cases hi : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env (.int (.fn "k" (.args [.var "p"])))
  · exact (rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting_holds_real.2 E (by simpa [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting.heads, rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain.heads] using hE)) env
      (by simpa [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewriting] using hi)
  · exact rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingWithRealScaleDomain_positive E env (by simpa only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] using ⟨hd, h₁.resolve_left hi, h₂.resolve_left hi⟩)

/-- The written reciprocal factor allows arbitrary splits at nonintegral order and positive scale. -/
def rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain : CalculusRule := { rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting with
    id := "integration.rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.2 (g cos)^p (a+b sin)^m (c+d sin)^n:94"
    conditions := [.defined (.fn "k" (.args [(.var "p")])),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.gt (.var "g") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.var "p"))] }

noncomputable def rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
private theorem rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain_positive (E : HeadInterpretation ℝ) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
      [.defined (.fn "k" (.args [.var "p"])), .gt (.var "g") (.int 0), .nint (.var "p")]
      rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain.body rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain.result rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain.integrals := by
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
    slope_values [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain] at hx
    slope_values [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting] at hx
    let z := env "e" + env "f" * x
    let u := env "g" * I.fn .csc z
    let v := env "g" * I.sin z
    have hu : 0 < u := RealRule.pos_of_not_int hn hx.1.1.2
    have htr : I.sin z ≠ 0 := L.fn.csc_ne _ hx.1.1.1
    have hsq : v * u = env "g" * env "g" := by
      dsimp only [v, u]
      rw [L.fn.csc_eq]
      change (env "g" * I.sin z) * (env "g" * (I.sin z)⁻¹) = _
      field_simp
    have hv : 0 < v := pos_of_mul_pos_left (hsq ▸ mul_pos hg₀ hg₀) hu.le
    have hV : P.powDefined v (env "p") := .inl hv
    have hUe : P.powDefined u (env "p" + -1 * I.ext.fn "k" [env "p"]) := .inl hu
    have hVe : P.powDefined v (env "p" + -1 * I.ext.fn "k" [env "p"]) := .inl hv
    have hG : P.powDefined (env "g") (2 * I.ext.fn "k" [env "p"]) := .inl hg₀
    have hfac := scaled_reciprocal_factor hg₀ hu hv hsq (env "p") (I.ext.fn "k" [env "p"])
    have hval := scaled_reciprocal_value hu hv hsq (env "p")
    exact And.intro hx (And.intro hV (And.intro hUe (And.intro hVe (And.intro hG (And.intro (L.pow_ne hV) (And.intro hfac hval))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain]
  slope_values [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting]
  obtain ⟨hx, hV, hUe, hVe, hG, hv₀, hfac, hval⟩ := near.self_of_nhds
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t ((env "g" * env "g") ^ env "p")).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, hf, _⟩ => hf)
  · let z := env "e" + env "f" * t
    let A := (env "a" + env "b" * I.cos z) ^ env "m"
    let B := (env "c" + env "d" * I.cos z) ^ env "n"
    let U := env "g" * I.fn .csc z
    let V := env "g" * I.sin z
    let K := I.ext.fn "k" [env "p"]
    change env "g" ^ (2 * K) * V ^ (env "p" + -1 * K) * U ^ (env "p" + -1 * K) *
      (A * B * (V ^ env "p")⁻¹) = U ^ env "p" * A * B
    change env "g" ^ (2 * K) * V ^ (env "p" + -1 * K) * U ^ (env "p" + -1 * K) = _ at hfac
    change (env "g" * env "g") ^ env "p" * (V ^ env "p")⁻¹ = U ^ env "p" at hval
    rw [hfac]
    linear_combination A * B * hval

theorem rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain.heads rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain .real := by
  refine ⟨by simp [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain.heads, AllHeadsHaveMeaning], fun E hE env hc => ?_⟩
  simp only [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
    ConditionHoldsWithPowers] at hc
  obtain ⟨hd, h₁, h₂⟩ := hc
  by_cases hi : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env (.int (.fn "k" (.args [.var "p"])))
  · exact (rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting_holds_real.2 E (by simpa [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting.heads, rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain.heads] using hE)) env
      (by simpa [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewriting] using hi)
  · exact rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingWithRealScaleDomain_positive E env (by simpa only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] using ⟨hd, h₁.resolve_left hi, h₂.resolve_left hi⟩)

end OSR.Rubi
