module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_06.StatedRules012To019
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Heads.LogGamma
import OSR.Rubi.Chapter08.Section08_06.ProofsRules001To017
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # The order-zero PolyGamma rules on the written LogGamma chart -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def polyGammaChart : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))

/-- The order-zero formula where its written predecessor has a value. -/
def rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart : CalculusRule := { rubi08_06Rule015PolygammaClosedForm with
  id := "integration.rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart"
  legacyId := some "rubi:8 Special functions/8.6 Gamma functions:13"
  offCutReal := [polyGammaChart]
  offCutComplex := [polyGammaChart]
  conditions := [.eq (.var "n") (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.heads : List HeadSemantics := rubi08_06Rule015PolygammaClosedForm.heads

theorem rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart_holds_complex :
    rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.HoldsForAllExponentsWithHeads rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.heads, rubi08_06Rule015PolygammaClosedForm.heads, AllHeadsHaveMeaning, Heads.polyGamma], fun E hE => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  have pg := Section08_06.PolyGammaDerivativeLaws.complex (by simp [rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.heads, rubi08_06Rule015PolygammaClosedForm.heads]) hE
  refine ⟨?_, antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane fun env hcs t hF => ?_⟩
  · apply branchCutsAreThin_of_hasNonzeroDerivativeNear
    intro env hcs t hF e he
    have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart])
    have he : e = polyGammaChart := List.mem_singleton.1 he
    subst e
    exact ⟨.of_forall fun _ => by simp [polyGammaChart, DefinedWithPowers],
      ⟨fun _ => env "b", .of_forall fun v => by
        simpa [rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart, rubi08_06Rule015PolygammaClosedForm, polyGammaChart, evalWithPowers] using
          And.intro (hasDerivAt_const_add_const_mul (a := env "a") (b := env "b") (t := v)) hb⟩⟩
  simp [rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart, rubi08_06Rule015PolygammaClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pg.head,
    pg.dom, K.pow_neg_one, CalculusRule.awayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcs hF ⊢
  simp only [polyGammaChart, List.mem_cons, List.not_mem_nil, or_false, forall_eq, DefinedWithPowers, evalWithPowers, Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, true_and, Filter.eventually_true] at hF
  generalize env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hn, hb⟩ := hcs
  subst n
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ polyGammaDomain (-1) := hF.2.mono fun _ h => Heads.mem_polyGammaDomain_neg_one h
  have H := (pg.deriv _ _ h1.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b))
  refine ⟨by simpa only [zero_add] using And.intro h1 (Or.inl hb : b ≠ 0 ∨ (PowerExtension.complexWithHeads E).powDefined b (-1)), ?_⟩
  rw [zero_add]
  refine (H.mul_const b⁻¹).congr_deriv ?_
  simp [hb, mul_assoc]

/-- The order-zero formula where its written predecessor has a value. -/
def rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart : CalculusRule := { rubi08_06Rule016LinearPowerTimesPolygammaReduction with
  id := "integration.rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart"
  legacyId := some "rubi:8 Special functions/8.6 Gamma functions:14"
  offCutComplex := [polyGammaChart]
  conditions := [.eq (.var "n") (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart.heads : List HeadSemantics := rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads

theorem rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart_holds_complex :
    rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart.HoldsForAllExponentsWithHeads rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart.heads, rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads, AllHeadsHaveMeaning, Heads.polyGamma], fun E hE => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  have pg := Section08_06.PolyGammaDerivativeLaws.complex (by simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart.heads, rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads]) hE
  refine ⟨?_, reductionHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane fun env hcs t hF => ?_⟩
  · apply branchCutsAreThin_of_hasNonzeroDerivativeNear
    intro env hcs t hF e he
    have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart])
    have he : e = polyGammaChart := List.mem_singleton.1 he
    subst e
    exact ⟨.of_forall fun _ => by simp [polyGammaChart, DefinedWithPowers],
      ⟨fun _ => env "b", .of_forall fun v => by
        simpa [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart, rubi08_06Rule016LinearPowerTimesPolygammaReduction, polyGammaChart, evalWithPowers] using
          And.intro (hasDerivAt_const_add_const_mul (a := env "a") (b := env "b") (t := v)) hb⟩⟩
  simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart, rubi08_06Rule016LinearPowerTimesPolygammaReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    pg.head, pg.dom, K.pow_neg_one, CalculusRule.awayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcs hF ⊢
  simp only [polyGammaChart, List.mem_cons, List.not_mem_nil, or_false, forall_eq, DefinedWithPowers, evalWithPowers, Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, true_and, Filter.eventually_true] at hF
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨rfl, _, _, hb⟩ := hcs
  have hp := hF.1.1
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ polyGammaDomain (-1) := hF.2.mono fun _ h => Heads.mem_polyGammaDomain_neg_one h
  simp only [zero_add] at ⊢
  have h2 : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c + d * x) (m + -1) :=
    eventually_pow_defined_of_int_shift K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := (pg.deriv _ _ h1.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b))
  obtain ⟨hq, H2⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt K hp.self_of_nhds
  refine (((H2.fun_mul H).mul_const b⁻¹).fun_add
    ((H1.const_mul (d * m * b⁻¹)).fun_neg)).congr_deriv ?_
  simp only [Function.comp, zero_add, neg_add_cancel]
  field_simp
  ring

/-- The order-zero formula where its written predecessor has a value. -/
def rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart : CalculusRule := { rubi08_06Rule016LinearPowerTimesPolygammaReduction with
  id := "integration.rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart"
  legacyId := some "rubi:8 Special functions/8.6 Gamma functions:14"
  offCutReal := [polyGammaChart]
  conditions := [.eq (.var "n") (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "b") (.int 0),
    .or (.or (.int (.var "m")) (.gt (.app2 .mul (.var "b") (.var "d")) (.int 0))) (.gt (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.pow (.var "b") (.int (-1))))) (.int 0))] }

noncomputable def rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart.heads : List HeadSemantics := rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads

/-- A positive argument lies in the order-zero source domain. -/
private theorem mem_realPolyGammaDomain_zero_of_pos {y : ℝ} (hy : 0 < y) :
    y ∈ realPolyGammaDomain 0 :=
  Or.inl ⟨⟨0, by simp⟩, fun k hk => by have := Nat.cast_nonneg (α := ℝ) k; linarith⟩

/-- A nonconstant affine function cannot vanish throughout the positive ray. -/
private theorem polyGammaChart_has_point {B D : ℝ} (hD : D ≠ 0) :
    ∃ y : ℝ, 0 < y ∧ B + D * y ≠ 0 := by
  by_cases h : B + D = 0
  · refine ⟨2, by norm_num, ?_⟩
    intro hn
    apply hD
    linarith
  · exact ⟨1, by norm_num, by simpa using h⟩

private theorem affine_positive_at_some_positive {C S : ℝ} (h : 0 < S ∨ 0 < C) :
    ∃ y : ℝ, 0 < y ∧ 0 < C + S * y := by
  rcases h with hs | hc
  · refine ⟨max 0 (-C / S) + 1, by positivity, ?_⟩
    have h1 : -C / S < max 0 (-C / S) + 1 := by linarith [le_max_right 0 (-C / S)]
    have h2 := (div_lt_iff₀ hs).1 h1
    linarith
  · have hh : ∀ᶠ y : ℝ in 𝓝 0, 0 < C + S * y :=
      ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
        (lt_mem_nhds (show 0 < C + S * 0 by simpa using hc)))
    have hh' := hh.filter_mono (show 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have : NeBot (𝓝[Set.Ioi (0 : ℝ)] 0) := nhdsGT_neBot 0
    exact (hh'.and self_mem_nhdsWithin).exists.imp fun _ h => ⟨h.2, h.1⟩

/-- The weighted source and the positive target chart have a common point exactly in these cases. -/
theorem realPowerOnPositiveRay (E : HeadInterpretation ℝ) {C S m : ℝ} (hS : S ≠ 0) :
    (∃ y : ℝ, 0 < y ∧ (PowerExtension.realWithHeads E).powDefined (C + S * y) m) ↔
      ((∃ k : ℤ, m = k) ∨ 0 < S) ∨ 0 < C := by
  constructor
  · rintro ⟨y, hy, hp⟩
    rcases hp with hp | ⟨_, hm⟩
    · by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg h.1.2 hy.le]
    · exact Or.inl (Or.inl hm)
  · rintro ((hm | hs) | hc)
    · obtain ⟨y, hy, hne⟩ := polyGammaChart_has_point (B := C) hS
      exact ⟨y, hy, Or.inr ⟨hne, hm⟩⟩
    · obtain ⟨y, hy, hp⟩ := affine_positive_at_some_positive (C := C) (Or.inl hs)
      exact ⟨y, hy, Or.inl hp⟩
    · obtain ⟨y, hy, hp⟩ := affine_positive_at_some_positive (S := S) (Or.inr hc)
      exact ⟨y, hy, Or.inl hp⟩

theorem rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart_holds_real :
    rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.HoldsForAllExponentsWithHeads rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.heads .real := by
  refine ⟨by simp [rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.heads, rubi08_06Rule015PolygammaClosedForm.heads, AllHeadsHaveMeaning, Heads.polyGamma], fun E hE => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have pg := Section08_06.PolyGammaDerivativeLaws.real (by simp [rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.heads, rubi08_06Rule015PolygammaClosedForm.heads]) hE
  refine ⟨?_, antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf pow_half_defined_iff_pos_real fun env hcs t hF => ?_⟩
  · intro env hcs _
    have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart])
    have hn := hcs (.eq (.var "n") (.int 0)) (by simp [rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart])
    have hn : env "n" = 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hn
    let x := (1 - env "a") / env "b"
    have hy : 0 < env "a" + env "b" * x := by dsimp [x]; field_simp; nlinarith
    have hY : ∀ᶠ v : ℝ in 𝓝 x, 0 < env "a" + env "b" * v :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually (lt_mem_nhds hy)
    refine ⟨x, hY.mono fun v hv => ?_⟩
    apply (definedWithPowers_undefinedOnBranchCutsOf pow_half_defined_iff_pos_real _ _).2
    simp [polyGammaChart, rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart, rubi08_06Rule015PolygammaClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, pg.dom, hn, hv, mem_realPolyGammaDomain_zero_of_pos]
  simp [rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart, rubi08_06Rule015PolygammaClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pg.head,
    pg.dom, K.pow_neg_one, CalculusRule.awayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcs hF ⊢
  simp only [polyGammaChart, List.mem_cons, List.not_mem_nil, or_false, forall_eq, DefinedWithPowers, evalWithPowers, Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, true_and, Filter.eventually_true] at hF
  generalize env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hn, hb⟩ := hcs
  subst n
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ realPolyGammaDomain (-1) := hF.2.mono fun _ h => Heads.mem_realPolyGammaDomain_neg_one h
  have H := (pg.deriv _ _ h1.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b))
  refine ⟨by simpa only [zero_add] using And.intro h1 (Or.inl hb : b ≠ 0 ∨ (PowerExtension.realWithHeads E).powDefined b (-1)), ?_⟩
  rw [zero_add]
  refine (H.mul_const b⁻¹).congr_deriv ?_
  simp [hb, mul_assoc]

theorem rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart_holds_real :
    rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart.HoldsForAllExponentsWithHeads rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart.heads .real := by
  refine ⟨by simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart.heads, rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads, AllHeadsHaveMeaning, Heads.polyGamma], fun E hE => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have pg := Section08_06.PolyGammaDerivativeLaws.real (by simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart.heads, rubi08_06Rule016LinearPowerTimesPolygammaReduction.heads]) hE
  refine ⟨?_, reductionHoldsForAllExponents_undefinedOnBranchCutsOf pow_half_defined_iff_pos_real fun env hcs t hF => ?_⟩
  · intro env hcs _
    have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart])
    have hn := hcs (.eq (.var "n") (.int 0)) (by simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart])
    have hn : env "n" = 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hn
    have hd := ne_zero_of_conditionHoldsWithPowers hcs "d" (by simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart])
    have hh := hcs _ (by simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart]; right; right; right; right; rfl)
    have hh : ((∃ k : ℤ, env "m" = k) ∨ 0 < env "b" * env "d") ∨
        0 < env "c" - env "a" * env "d" / env "b" := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
        (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, hb, sub_eq_add_neg, div_eq_mul_inv] using hh
    have hS : 0 < env "d" / env "b" ↔ 0 < env "b" * env "d" := by
      simp only [div_pos_iff, mul_pos_iff, and_comm (a := 0 < env "d"), and_comm (a := env "d" < 0)]
    obtain ⟨y, hy, hy'⟩ := (realPowerOnPositiveRay E (div_ne_zero hd hb)).2
      (hh.imp (Or.imp_right hS.mpr) id)
    let x := (y - env "a") / env "b"
    have hyx : 0 < env "a" + env "b" * x := by dsimp [x]; field_simp; nlinarith
    have hpx : (PowerExtension.realWithHeads E).powDefined (env "c" + env "d" * x) (env "m") := by
      have he : env "c" + env "d" * x = env "c" - env "a" * env "d" / env "b" + (env "d" / env "b") * y := by
        dsimp [x]
        ring
      rwa [he]
    have hY : ∀ᶠ v : ℝ in 𝓝 x, 0 < env "a" + env "b" * v :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually (lt_mem_nhds hyx)
    have hP : ∀ᶠ v : ℝ in 𝓝 x, (PowerExtension.realWithHeads E).powDefined (env "c" + env "d" * v) (env "m") :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually (K.defined_nhds _ _ hpx)
    refine ⟨x, (hY.and hP).mono fun v ⟨hv, hp⟩ => ?_⟩
    apply (definedWithPowers_undefinedOnBranchCutsOf pow_half_defined_iff_pos_real _ _).2
    simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart, rubi08_06Rule016LinearPowerTimesPolygammaReduction, polyGammaChart, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, pg.dom, hn, hv, hp, mem_realPolyGammaDomain_zero_of_pos]
  simp [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart, rubi08_06Rule016LinearPowerTimesPolygammaReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    pg.head, pg.dom, K.pow_neg_one, CalculusRule.awayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcs hF ⊢
  simp only [polyGammaChart, List.mem_cons, List.not_mem_nil, or_false, forall_eq, DefinedWithPowers, evalWithPowers, Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, true_and, Filter.eventually_true] at hF
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨rfl, _, _, hb, _⟩ := hcs
  have hp := hF.1.1
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ realPolyGammaDomain (-1) := hF.2.mono fun _ h => Heads.mem_realPolyGammaDomain_neg_one h
  simp only [zero_add] at ⊢
  have h2 : ∀ᶠ x in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (c + d * x) (m + -1) :=
    eventually_pow_defined_of_int_shift K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := (pg.deriv _ _ h1.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b))
  obtain ⟨hq, H2⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt K hp.self_of_nhds
  refine (((H2.fun_mul H).mul_const b⁻¹).fun_add
    ((H1.const_mul (d * m * b⁻¹)).fun_neg)).congr_deriv ?_
  simp only [Function.comp, zero_add, neg_add_cancel]
  field_simp
  ring

/-- At `x=0` the affine arguments are both `1`, at order `n=0` and weight `m=1`. -/
noncomputable def polyGammaZeroSample (𝕜 : Type) [Zero 𝕜] [One 𝕜] (v : String) : 𝕜 :=
  if v = "n" ∨ v = "x" then 0 else 1

theorem rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart_instance_complex :
    let E : HeadInterpretation ℂ := HeadInterpretation.ofList [(Heads.polyGamma.sym, (Heads.polyGamma.complex).getD (.point (fun _ => 0) (fun _ => False)))]
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.conditions, ConditionHoldsWithPowers I P (polyGammaZeroSample ℂ) c) ∧
      DefinedWithPowers I P (polyGammaZeroSample ℂ) (rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.awayFromBranchCuts rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.offCutComplex).body := by
  have hz : (1 : ℂ) ∈ polyGammaDomain 0 := by
    exact Or.inl ⟨⟨0, by simp⟩, fun k hk => by
      apply_fun Complex.re at hk
      norm_num at hk
      have h := Nat.cast_nonneg (α := ℝ) k; linarith⟩
  norm_num [rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart, rubi08_06Rule015PolygammaClosedForm, polyGammaChart, polyGammaZeroSample, Heads.polyGamma,
    HeadInterpretation.ofList, lookupMeaning, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf, PowerExtension.complexWithHeads,
    Complex.mem_slitPlane_iff, intValue?_intCast, hz]

theorem rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart_instance_complex :
    let E : HeadInterpretation ℂ := HeadInterpretation.ofList [(Heads.polyGamma.sym, (Heads.polyGamma.complex).getD (.point (fun _ => 0) (fun _ => False)))]
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart.conditions, ConditionHoldsWithPowers I P (polyGammaZeroSample ℂ) c) ∧
      DefinedWithPowers I P (polyGammaZeroSample ℂ) (rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart.awayFromBranchCuts rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart.offCutComplex).body := by
  have hz : (1 : ℂ) ∈ polyGammaDomain 0 := by
    exact Or.inl ⟨⟨0, by simp⟩, fun k hk => by
      apply_fun Complex.re at hk
      norm_num at hk
      have h := Nat.cast_nonneg (α := ℝ) k; linarith⟩
  norm_num [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnLogGammaChart, rubi08_06Rule016LinearPowerTimesPolygammaReduction, polyGammaChart, polyGammaZeroSample, Heads.polyGamma,
    HeadInterpretation.ofList, lookupMeaning, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf, PowerExtension.complexWithHeads,
    Complex.mem_slitPlane_iff, intValue?_intCast, hz]

theorem rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart_instance_real :
    let E : HeadInterpretation ℝ := HeadInterpretation.ofList [(Heads.polyGamma.sym, (Heads.polyGamma.real).getD (.point (fun _ => 0) (fun _ => False)))]
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.conditions, ConditionHoldsWithPowers I P (polyGammaZeroSample ℝ) c) ∧
      DefinedWithPowers I P (polyGammaZeroSample ℝ) (rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.awayFromBranchCuts rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart.offCutReal).body := by
  have hz : (1 : ℝ) ∈ realPolyGammaDomain 0 := by
    exact Or.inl ⟨⟨0, by simp⟩, fun k hk => by 
      have h := Nat.cast_nonneg (α := ℝ) k; linarith⟩
  norm_num [rubi08_06Rule015PolygammaClosedFormAtZeroOnLogGammaChart, rubi08_06Rule015PolygammaClosedForm, polyGammaChart, polyGammaZeroSample, Heads.polyGamma,
    HeadInterpretation.ofList, lookupMeaning, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf, PowerExtension.realWithHeads,
    Complex.mem_slitPlane_iff, intValue?_intCast, hz]

theorem rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart_instance_real :
    let E : HeadInterpretation ℝ := HeadInterpretation.ofList [(Heads.polyGamma.sym, (Heads.polyGamma.real).getD (.point (fun _ => 0) (fun _ => False)))]
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart.conditions, ConditionHoldsWithPowers I P (polyGammaZeroSample ℝ) c) ∧
      DefinedWithPowers I P (polyGammaZeroSample ℝ) (rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart.awayFromBranchCuts rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart.offCutReal).body := by
  have hz : (1 : ℝ) ∈ realPolyGammaDomain 0 := by
    exact Or.inl ⟨⟨0, by simp⟩, fun k hk => by 
      have h := Nat.cast_nonneg (α := ℝ) k; linarith⟩
  norm_num [rubi08_06Rule016LinearPowerTimesPolygammaReductionAtZeroOnRealLogGammaChart, rubi08_06Rule016LinearPowerTimesPolygammaReduction, polyGammaChart, polyGammaZeroSample, Heads.polyGamma,
    HeadInterpretation.ofList, lookupMeaning, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf, PowerExtension.realWithHeads,
    Complex.mem_slitPlane_iff, intValue?_intCast, hz]

end OSR.Rubi
