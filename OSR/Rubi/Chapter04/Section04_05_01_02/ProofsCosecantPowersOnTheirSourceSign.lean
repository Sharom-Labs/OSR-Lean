module

public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Comparison
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Cosecant powers on the sign chart determined by the source

The sine may have either sign when both orders are integral. Otherwise
it must be positive wherever the source is defined. The test is on the
source domain, not on all phases: `0 * source` retains that domain.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def phaseSine : Expr := .app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
private def sourceSign : Condition := .pred Heads.differByPositiveReal.sym "x"
  (.args [.app2 .add (.app2 .mul (.int 0) rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting.body) phaseSine, .int 0]) (.args [])

/-- The two orders can be arbitrary when the source forces positive sine. -/
def rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingOnSourceSign : CalculusRule :=
  { rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting with
    id := "integration.rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingOnSourceSign"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m.m:84"
    conditions := [.or (.int (.var "m")) (.pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .add (.app2 .mul (.int 0) (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.int 0)]) (.args [])),
    .or (.int (.var "n")) (.pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .add (.app2 .mul (.int 0) (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.int 0)]) (.args []))] }


def rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingOnSourceSign.heads : List HeadSemantics :=
  [Heads.differByPositiveReal]

private theorem scale_power {v u p : ℝ} (hv : v ≠ 0) (hu : RealPowerIsDefined u p)
    (hs : (∃ j : ℤ, p = j) ∨ 0 < v) :
    RealPowerIsDefined v p ∧ RealPowerIsDefined (v * u) p ∧ (v * u) ^ p = v ^ p * u ^ p := by
  rcases hs with ⟨j, rfl⟩ | h
  · exact ⟨.inr ⟨hv, j, rfl⟩, .inr ⟨mul_ne_zero hv hu.ne_zero, j, rfl⟩, by simp [Real.rpow_intCast, mul_zpow]⟩
  by_cases hi : ∃ j : ℤ, p = j
  · obtain ⟨j, rfl⟩ := hi
    exact ⟨.inl h, .inr ⟨mul_ne_zero hv hu.ne_zero, j, rfl⟩, by simp [Real.rpow_intCast, mul_zpow]⟩
  exact ⟨.inl h, .inl (mul_pos h (hu.pos hi)), Real.mul_rpow h.le (hu.pos hi).le⟩

private theorem csc_transfer {v a b d m n : ℝ} (hv : v ≠ 0)
    (hm : RealPowerIsDefined (a + b * v⁻¹) m) (hn : RealPowerIsDefined (d * v⁻¹) n)
    (sm : (∃ j : ℤ, m = j) ∨ 0 < v) (sn : (∃ j : ℤ, n = j) ∨ 0 < v) :
    RealPowerIsDefined v n ∧ RealPowerIsDefined (b + a * v) m ∧ RealPowerIsDefined v (m + n) ∧
      v ^ (m + n) ≠ 0 ∧ v ^ n * (d * v⁻¹) ^ n = d ^ n ∧
      (d * v⁻¹) ^ n * (a + b * v⁻¹) ^ m =
        (v ^ n * (d * v⁻¹) ^ n) * ((b + a * v) ^ m * (v ^ (m + n))⁻¹) := by
  obtain ⟨vm, ha, ea⟩ := scale_power hv hm sm
  obtain ⟨vn, _, ed⟩ := scale_power hv hn sn
  have ea' : v * (a + b * v⁻¹) = b + a * v := by field_simp; ring
  have ed' : v * (d * v⁻¹) = d := by field_simp
  rw [ea'] at ha ea
  rw [ed'] at ed
  have hsum : RealPowerIsDefined v (m + n) := by
    rcases vm with h | ⟨_, j, hj⟩
    · exact .inl h
    rcases vn with h | ⟨_, k, hk⟩
    · exact .inl h
    exact .inr ⟨hv, j + k, by rw [hj, hk, Int.cast_add]⟩
  refine ⟨vn, ha, hsum, hsum.pow_ne, ed.symm, ?_⟩
  rw [ea, vm.add vn]
  field_simp [vm.pow_ne, vn.pow_ne]

set_option linter.unusedSimpArgs false in
/-- The written factor is locally constant on all source components in the guard. -/
theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingOnSourceSign_holds_real :
    (rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingOnSourceSign).HoldsForAllExponentsWithHeads rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingOnSourceSign.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingOnSourceSign.heads,
    Heads.differByPositiveReal], fun E hE => ?_⟩
  have hA := hE Heads.differByPositiveReal (by simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingOnSourceSign.heads]) _ rfl
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hc₁ := hc (.or (.int (.var "m")) sourceSign) (List.mem_cons_self)
  have hc₂ := hc (.or (.int (.var "n")) sourceSign) (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [ConditionHoldsWithPowers] at hc₁ hc₂
  have above (h : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env sourceSign) : ∀ y : ℝ,
      Real.sin (env "e" + env "f" * y) ≠ 0 →
      RealPowerIsDefined (env "d" * (Real.sin (env "e" + env "f" * y))⁻¹) (env "n") →
      RealPowerIsDefined (env "a" + env "b" * (Real.sin (env "e" + env "f" * y))⁻¹) (env "m") →
      0 < Real.sin (env "e" + env "f" * y) := by
    simp only [sourceSign, ConditionHoldsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      evalBodies, FieldInterpretation.withHeadInterpretation] at h
    have h := (hA _ _).1 h.2.2
    simp [Heads.differByPositiveRealMeaning, evalWithPowers, evalArgumentsWithPowers, phaseSine,
      DefinedWithPowers, DefinedArgumentsWithPowers, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, RealFunctions.csc] at h
    exact fun y hv hn hm => h y hv hn hv hm
  simp [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingOnSourceSign, rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, DefinedWithPowers, evalWithPowers, pow_defined_iff_real, realWithHeads_pow,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, RealFunctions.csc, Real.rpow_neg_one] at hF ⊢
  simp [DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    intValue?_eq_some_iff] at hc₁ hc₂
  let v := fun x : ℝ => Real.sin (env "e" + env "f" * x)
  let G := fun y : ℝ => RealPowerIsDefined (env "d" * (v y)⁻¹) (env "n") ∧
    RealPowerIsDefined (env "a" + env "b" * (v y)⁻¹) (env "m")
  have signs (y : ℝ) (hy : v y ≠ 0) (hg : G y) :
      ((∃ k : ℤ, env "m" = k) ∨ 0 < v y) ∧ ((∃ k : ℤ, env "n" = k) ∨ 0 < v y) := by
    exact ⟨hc₁.imp id (fun h => above h y hy hg.1 hg.2), hc₂.imp id (fun h => above h y hy hg.1 hg.2)⟩
  have hv : v x ≠ 0 := hF.1.1
  have hg : G x := ⟨hF.1.2, hF.2.2⟩
  have hs := signs x hv hg
  obtain ⟨vn, ha, hsum, hz, _, he⟩ := csc_transfer hv hg.2 hg.1 hs.1 hs.2
  refine ⟨⟨vn, hv, hg.1⟩, ?_, he, ?_⟩
  · exact ⟨ha, hsum, .inl hz⟩
  · have hv' : ContinuousAt v x := by dsimp [v]; fun_prop
    have hi := hv'.inv₀ hv
    have hd : ContinuousAt (fun y => env "d" * (v y)⁻¹) x := continuousAt_const.mul hi
    have hb : ContinuousAt (fun y => env "a" + env "b" * (v y)⁻¹) x :=
      continuousAt_const.add (continuousAt_const.mul hi)
    have h1 := hd.eventually ((PowerDerivativeLaws.realWithHeads E).defined_nhds _ _ hg.1)
    have h2 := hb.eventually ((PowerDerivativeLaws.realWithHeads E).defined_nhds _ _ hg.2)
    refine (hasDerivAt_const x (env "d" ^ env "n")).congr_of_eventuallyEq ?_
    filter_upwards [hv'.eventually_ne hv, h1, h2] with y hy h1 h2
    exact (csc_transfer hy h2 h1 (signs y hy ⟨h1, h2⟩).1 (signs y hy ⟨h1, h2⟩).2).2.2.2.2.1

/-- At negative sine, both orders must be integers: the written weight uses `v^n`
and its residual uses `v^(m+n)`. -/
theorem csc_affine_orders_of_negative_sine {v m n : ℝ} (hv : v < 0)
    (hn : RealPowerIsDefined v n) (hmn : RealPowerIsDefined v (m + n)) :
    (∃ j : ℤ, m = j) ∧ (∃ j : ℤ, n = j) := by
  have hn' := hn.exists_int_of_not_pos hv.not_gt
  obtain ⟨j, hj⟩ := hn'
  obtain ⟨k, hk⟩ := hmn.exists_int_of_not_pos hv.not_gt
  exact ⟨⟨k - j, by rw [Int.cast_sub]; linarith⟩, ⟨j, hj⟩⟩

set_option linter.unusedSimpArgs false in
/-- The discriminant can vanish even when both orders are fractional. -/
theorem rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingOnSourceSign_instance_real :
    let E := HeadInterpretation.ofList [(Heads.differByPositiveReal.sym, Heads.differByPositiveRealMeaning (𝕜 := ℝ))]
    let env : String → ℝ := fun s => if s = "e" then Real.pi / 2 else if s = "f" then 0 else
      if s = "m" ∨ s = "n" then 1/2 else 1
    let r := rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingOnSourceSign
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env "x" 0) r.body := by
  norm_num [rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewritingOnSourceSign,
    rubi04_05_01_02Rule084CscPowerTimesPowerOfLinearInCscRewriting, sourceSign, phaseSine, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, evalBodiesAsFunctions,
    evalBodiesAsFunctionsWithPowers, evalBodies, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_defined_iff_real, realWithHeads_pow, RealPowerIsDefined, RealFunctions.csc, Heads.differByPositiveReal,
    HeadInterpretation.ofList, Heads.differByPositiveRealMeaning, lookupMeaning, DefinedSomewhereWithPowers, intValue?_eq_some_iff]

end OSR.Rubi
