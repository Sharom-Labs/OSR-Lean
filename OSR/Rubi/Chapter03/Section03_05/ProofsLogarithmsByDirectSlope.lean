module

public import OSR.Rubi.Chapter03.Section03_05.ProofsLogarithmsByClippedAffineBranches
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_05.ProofsRules016To019ByReduction
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.RepeatedEulerWitness

@[expose] public noncomputable section

/-! # Integrate the radical logarithm by parts without rationalizing its slope -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev logRadicalQ : Expr := foldA (foldA (foldV "a") (foldM (foldV "b") (foldV "x")))
  (foldM (foldV "c") (.pow (foldV "x") (.int 2)))
abbrev logRadicalRoot : Expr := foldRoot logRadicalQ
abbrev logRadicalU : Expr := foldA (foldOffset (foldV "x")) (foldM (foldV "f") logRadicalRoot)
abbrev logRadicalBody (weighted : Bool) : Expr := foldWithWeight weighted (foldLog logRadicalU)
abbrev logRadicalPrimitiveWeight (weighted : Bool) : Expr := if weighted then
  foldD (.pow (foldM (foldV "g") (foldV "x")) (foldA (foldV "m") (.int 1)))
    (foldM (foldV "g") (foldA (foldV "m") (.int 1))) else foldV "x"
abbrev logRadicalRatio : Expr := foldD
  (foldA (foldM (foldM (.int 2) (foldV "e")) logRadicalRoot)
    (foldM (foldV "f") (foldA (foldV "b") (foldM (foldM (.int 2) (foldV "c")) (foldV "x")))))
  (foldM (foldM (.int 2) logRadicalRoot) logRadicalU)
abbrev logRadicalSimpleQ : Condition := .or (.ne (foldV "a") (.int 0))
  (.or (.ne (foldV "b") (.int 0)) (.ne (foldV "c") (.int 0)))
abbrev logRadicalOrder (weighted : Bool) : List Condition := if weighted then [.ne (foldV "m") (.int (-1))] else []

def logRadicalByDirectSlope (r : CalculusRule) (weighted : Bool) : CalculusRule :=
  { r with
    id := r.id ++ "ByDirectSlope", offCutReal := [], excluded := [logRadicalQ], offCutComplex := []
    conditions := logRadicalSimpleQ :: logRadicalOrder weighted
    result := foldS (foldM (logRadicalPrimitiveWeight weighted) (foldLog logRadicalU)) (foldV "I1")
    integrals := [("I1", foldM (logRadicalPrimitiveWeight weighted) logRadicalRatio)] }

private theorem log_radical_weight_primitive (E : HeadInterpretation ℝ) {g m t : ℝ} (h :
    (PowerExtension.realWithHeads E).powDefined (g*t) m) (hm : m ≠ -1) :
    HasDerivAt (fun y : ℝ => (g*y)^(m+1) / (g*(m+1))) ((g*t)^m) t := by
  have K := PowerDerivativeLaws.realWithHeads E
  have h0 := K.ne_zero _ _ h
  have hg := left_ne_zero_of_mul h0
  have ht := right_ne_zero_of_mul h0
  have hs : (PowerExtension.realWithHeads E).powDefined (g*t) (m+1) := by
    simpa using K.shift_defined _ _ 1 h
  have h2 := K.hasDerivAt_affine_pow_div (a := 0) (b := g) (t := t) (p := m+1) (by simpa using hs)
  simp only [zero_add] at h2
  have hh : (g*t)^(m+1) = (g*t)^m*(g*t) := by
    simpa [PowerExtension.realWithHeads] using K.pow_add_int _ m 1 h0
  change HasDerivAt (fun y : ℝ => (g*y)^(m+1)) ((m+1)*g*(g*t)^(m+1)/(g*t)) t at h2
  refine (h2.div_const (g*(m+1))).congr_deriv ?_
  rw [hh]
  field_simp [hg, ht, show m+1 ≠ 0 by intro hh; exact hm (eq_neg_of_add_eq_zero_left hh)]

private theorem log_radical_glue_direct {A L Φ : ℝ → ℝ} {t w k : ℝ}
    (ha : HasDerivAt A w t) (hl : HasDerivAt L k t) (hp : HasDerivAt Φ (A t*k) t) :
    HasDerivAt (fun y => A y * L y - Φ y) (w * L t) t := by
  exact ((ha.fun_mul hl).sub hp).congr_deriv (by ring)

local notation "WD" => DefinedWithPowers
local macro "read_real_log" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp [$ts,*, logRadicalBody, logRadicalU, logRadicalQ, logRadicalRoot, foldWeight,
    logRadicalPrimitiveWeight, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update,
    intValue?_eq_some_iff, Real.rpow_natCast, foldSource,
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction,
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction,
    PowerExtension.realWithHeads, undefinedAtZerosOf, assignmentWithIntegralValues, -eventually_and] $[$loc]?)

private theorem log_radical_direct_real (weighted : Bool) :
    (logRadicalByDirectSlope (foldSource weighted) weighted).HoldsForAllExponentsWithHeads [] .real := by
  let r := logRadicalByDirectSlope (foldSource weighted) weighted
  have hx : (foldSource weighted).x = "x" := by cases weighted <;> rfl
  have hB : (foldSource weighted).body = logRadicalBody weighted := by cases weighted <;> rfl
  have hS : (foldSource weighted).shape = .antiderivRec := by cases weighted <;> rfl
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let V := evalWithPowers I P
  let D := DefinedWithPowers I P
  have hcoef (env : String → ℝ) (hc : ∀ k ∈ r.conditions, ConditionHoldsWithPowers I P env k) :
      env "a" ≠ 0 ∨ env "b" ≠ 0 ∨ env "c" ≠ 0 := by
    have h := hc logRadicalSimpleQ (List.mem_cons_self ..)
    simpa [logRadicalSimpleQ, I, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real] using h
  change ExcludedPointsAreIsolatedForAllExponents I P (foldSource weighted).x r.conditions r.body [logRadicalQ] ∧
    r.HoldsOnDomain I P D (ConditionHoldsWithPowers I P) (undefinedAtZerosOf r.body [logRadicalQ])
  have hpow2 (y : ℝ) : ∃ n : ℤ, (2 : ℝ) = ↑n ∧ (n < 0 → y ≠ 0) :=
    ⟨2, by norm_num, by norm_num⟩
  refine ⟨?_, ?_⟩
  · intro env hc t _ q hq
    have heq := List.mem_singleton.1 hq
    subst q
    have hn : ∀ᶠ y in 𝓝[≠] t, env "a" + env "b"*y + env "c"*y^2 ≠ 0 := by
      by_cases h : env "c" = 0
      · by_cases hb : env "b" = 0
        · have ha := (hcoef env hc).resolve_right (by simp [h, hb])
          simpa [h, hb] using (Eventually.of_forall (fun _ : ℝ => ha) : ∀ᶠ _ in 𝓝[≠] t, env "a" ≠ 0)
        · simpa [h] using eventually_ne_zero_linear (env "a") hb t
      · exact eventually_ne_zero_quadratic (env "a") (env "b") h t
    rw [hx]
    filter_upwards [hn] with y hy
    read_real_log [I, P, V, hpow2 y]
    exact hy
  · simp only [CalculusRule.HoldsOnDomain, r, logRadicalByDirectSlope, hx, hS, hB]
    intro env hcs t hF
    let a := env "a"; let b := env "b"; let c := env "c"
    let d := env "d"; let e := env "e"; let f := env "f"
    let g := env "g"; let m := env "m"
    let Q (y : ℝ) := a+b*y+c*y^2
    let U (y : ℝ) := d+e*y+f*Real.sqrt (Q y)
    let K (y : ℝ) := ((2*e*Real.sqrt (Q y)+f*(b+2*c*y))/(2*Real.sqrt (Q y)*U y))
    let A (y : ℝ) := if weighted then (g*y)^(m+1)/(g*(m+1)) else y
    let W (y : ℝ) := if weighted then (g*y)^m else 1
    let Dweight (y : ℝ) : Prop := if weighted then P.powDefined (g*y) m else True
    have hFD : ∀ᶠ y in 𝓝 t, Dweight y ∧ 0 < Q y ∧ 0 < U y := by
      filter_upwards [hF] with y hy
      cases weighted <;> read_real_log [D, I, P, Dweight, Q, U, a, b, c, d, e, f, g, m, foldWithWeight, hpow2 y] at hy ⊢
      · exact ⟨lt_of_le_of_ne hy.1.1 (Ne.symm hy.2), hy.1.2⟩
      · exact ⟨hy.1.1, lt_of_le_of_ne hy.1.2.1 (Ne.symm hy.2), hy.1.2.2⟩
    have hm : weighted = true → m ≠ -1 := by
      intro hw
      have h := hcs (.ne (foldV "m") (.int (-1))) (by simp [logRadicalOrder, hw])
      simpa [m, ConditionHoldsWithPowers, evalWithPowers] using h.2.2
    have hA : HasDerivAt A (W t) t := by
      cases weighted
      · exact hasDerivAt_id t
      · exact log_radical_weight_primitive E hFD.self_of_nhds.1 (hm rfl)
    have hGood (y : ℝ) (hy : Dweight y ∧ 0 < Q y ∧ 0 < U y) :
        (if weighted then P.powDefined (g*y) (m+1) ∧ g ≠ 0 ∧ m+1 ≠ 0 else True) ∧ Real.sqrt (Q y) ≠ 0 := by
      refine ⟨?_, (Real.sqrt_pos.2 hy.2.1).ne'⟩
      cases weighted
      · trivial
      · have Lpow := PowerDerivativeLaws.realWithHeads E
        exact ⟨by simpa using Lpow.shift_defined _ _ 1 hy.1,
          left_ne_zero_of_mul (Lpow.ne_zero _ _ hy.1), fun hz => hm rfl (eq_neg_of_add_eq_zero_left hz)⟩
    have hL : HasDerivAt (Real.log ∘ U) (K t) t := by
      obtain ⟨hw, hq, hu⟩ := hFD.self_of_nhds
      let C := SquareRootLaws.real E
      have hqD : I.rootDefined (Q t) 2 := ⟨by norm_num [intValue?_eq_some_iff], hq.le⟩
      obtain ⟨hs, hd⟩ := Section03_05.hasDerivAt_linear_add_sqrt_quadratic (d := d) (e := e) (f := f) C hqD hq.ne'
      refine ((Real.hasDerivAt_log hu.ne').comp t hd).congr_deriv ?_
      change (U t)⁻¹ * ((2 * e * Real.sqrt (Q t) + f * (b + 2 * c * t)) * (2 * Real.sqrt (Q t))⁻¹) = K t
      simp [K, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    refine ⟨?_, ?_⟩
    · intro i hi
      obtain rfl := List.mem_singleton.1 hi
      filter_upwards [hFD] with y hy
      have good := hGood y hy
      cases weighted <;> read_real_log [D, I, P, Dweight, Q, U, a, b, c, d, e, f, g, m,
        logRadicalPrimitiveWeight, hy.2.1.le, hy.2.2, hy.2.2.ne', good.2, hpow2 y]
      simpa [P, PowerExtension.realWithHeads, g, m] using good.1
    · intro Φ hΦ
      have hp := hΦ _ (List.mem_singleton_self _)
      have hp' : HasDerivAt (Φ "I1") (A t*K t) t := by
        cases weighted <;> simpa [logRadicalPrimitiveWeight, V, I, P, A, K, U, Q, a, b, c, d, e, f, g, m, evalWithPowers,
          FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real,
          Function.update, Real.rpow_natCast] using hp
      refine ⟨?_, ?_⟩
      · filter_upwards [hFD] with y hy
        have good := hGood y hy
        cases weighted <;> read_real_log [D, I, P, Dweight, Q, U, a, b, c, d, e, f, g, m, hy.2.1.le,
          hy.2.2, hpow2 y]
        simpa [P, PowerExtension.realWithHeads, g, m] using good.1
      · have HH := log_radical_glue_direct hA hL hp'
        cases weighted <;>
          simpa [logRadicalPrimitiveWeight, logRadicalU, logRadicalBody, V, I, P, A, W, U, Q, a, b, c, d, e, f, g, m, evalWithPowers, assignmentWithIntegralValues,
            FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real,
            Function.update, Real.rpow_natCast, foldWithWeight, undefinedAtZerosOf, Function.comp_def] using HH


abbrev logRadicalZeroConditions (weighted : Bool) : List Condition :=
  [.eq (foldV "a") (.int 0), .eq (foldV "b") (.int 0), .eq (foldV "c") (.int 0),
   .eq (foldV "e") (.int 0)] ++ logRadicalOrder weighted

def logRadicalAtZeroQuadratic (r : CalculusRule) (weighted : Bool) : CalculusRule :=
  { r with
    id := r.id ++ "AtZeroQuadratic", shape := .antideriv, integrals := [], offCutComplex := []
    conditions := logRadicalZeroConditions weighted
    result := foldM (logRadicalPrimitiveWeight weighted) (foldLog (foldV "d")) }

private theorem log_radical_zero_real (weighted : Bool) :
    (logRadicalAtZeroQuadratic (foldSource weighted) weighted).HoldsForAllExponents .real := by
  let r := logRadicalAtZeroQuadratic (foldSource weighted) weighted
  let I := FieldInterpretation.real
  let P := PowerExtension.real
  let D := DefinedWithPowers I P
  have hx : (foldSource weighted).x = "x" := by cases weighted <;> rfl
  have hB : (foldSource weighted).body = logRadicalBody weighted := by cases weighted <;> rfl
  change r.HoldsOnDomain I P D (ConditionHoldsWithPowers I P) r.body
  simp only [CalculusRule.HoldsOnDomain, r, logRadicalAtZeroQuadratic, hx, hB]
  intro env hc t hF
  have hz (s : String) (h : s ∈ ["a", "b", "c", "e"]) : env s = 0 := by
    have hq := hc (.eq (foldV s) (.int 0)) (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> simp [logRadicalZeroConditions])
    simpa [evalWithPowers, I, P, FieldInterpretation.real] using hq.2.2
  have ha := hz "a" (by simp); have hb := hz "b" (by simp)
  have hq := hz "c" (by simp); have he := hz "e" (by simp)
  have hpow2 (y : ℝ) : ∃ n : ℤ, (2 : ℝ) = ↑n ∧ (n < 0 → y ≠ 0) :=
    ⟨2, by norm_num, by norm_num⟩
  have hm : weighted = true → env "m" ≠ -1 := by
    intro hw
    simpa [evalWithPowers, I, P, FieldInterpretation.real] using
      (hc (.ne (foldV "m") (.int (-1))) (by simp [logRadicalZeroConditions, logRadicalOrder, hw])).2.2
  have hD (y : ℝ) (hy : D (Function.update env "x" y) (logRadicalBody weighted)) :
      0 < env "d" ∧ (if weighted then P.powDefined (env "g" * y) (env "m") else True) := by
    cases weighted <;> read_real_log [D, I, P, PowerExtension.real, hpow2 y, foldWithWeight, ha, hb, hq, he] at hy ⊢
    · exact hy
    · exact hy.symm
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with y hy
    have hw := hD y hy
    cases weighted
    · read_real_log [D, I, P, PowerExtension.real, hw.1]
    · have K := PowerDerivativeLaws.realWithHeads (.none)
      have h : (PowerExtension.realWithHeads (.none)).powDefined (env "g" * y) (env "m") := hw.2
      have hp : (PowerExtension.realWithHeads (.none)).powDefined (env "g" * y) (env "m" + 1) := by
        simpa using K.shift_defined _ _ 1 h
      have hg := left_ne_zero_of_mul (K.ne_zero _ _ h)
      have hn : env "m" + 1 ≠ 0 := fun h => hm rfl (eq_neg_of_add_eq_zero_left h)
      read_real_log [D, I, P, PowerExtension.real, hw.1, hg, hn]
      simpa [PowerExtension.realWithHeads, hg] using hp
  · have hy := (hD t hF.self_of_nhds).2
    cases weighted
    · simpa [I, P, PowerExtension.real, evalWithPowers, FieldInterpretation.real, Function.update,
        logRadicalPrimitiveWeight, logRadicalBody, foldWithWeight, ha, hb, hq, he] using
        (hasDerivAt_id t).mul_const (Real.log (env "d"))
    · have H := log_radical_weight_primitive (.none) hy (hm rfl)
      simpa [I, P, PowerExtension.real, evalWithPowers, FieldInterpretation.real, Function.update,
        logRadicalPrimitiveWeight, logRadicalBody, foldWithWeight, ha, hb, hq, he] using
        H.mul_const (Real.log (env "d"))


private theorem real_log_fold_center {a b c t : ℝ}
    (hF : ∀ᶠ y in 𝓝 t, 0 ≤ a+b*y+c*y^2) (hz : a+b*t+c*t^2 = 0)
    (hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : 0 < c ∧ b^2-4*a*c = 0 ∧ -b/(2*c) = t := by
  let Q (y : ℝ) := a+b*y+c*y^2
  have hmin : IsLocalMin Q t := hF.mono fun y hy => by change Q t ≤ Q y; rw [show Q t = 0 from hz]; exact hy
  have hq : HasDerivAt Q (b + 2*c*t) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).fun_add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast; ring
  have hB := hmin.hasDerivAt_eq_zero hq
  have hC : c ≠ 0 := by
    intro h
    have hb : b = 0 := by simpa [h] using hB
    have ha : a = 0 := by simpa [h, hb] using hz
    simpa [ha, hb, h] using hn
  have hPos : 0 < c := by
    obtain ⟨y, hy, ht⟩ := ((hF.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[≠] t, y ≠ t)).exists
    have hQ : a+b*y+c*y^2 = c*(y-t)^2 := by linear_combination hz + (y-t)*hB
    rw [hQ] at hy
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left hy (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))) (Ne.symm hC)
  refine ⟨hPos, ?_, ?_⟩
  · linear_combination (b + 2*c*t)*hB - 4*c*hz
  · apply (div_eq_iff (mul_ne_zero (by norm_num) hC)).2
    linear_combination -hB

private theorem log_radical_real_covers_at (E : HeadInterpretation ℝ) (weighted : Bool) :
    (CoverageReading.real E).CoversAt (foldSource weighted)
      [logRadicalByDirectSlope (foldSource weighted) weighted,
       foldRealLogRule (foldSource weighted) weighted, logRadicalAtZeroQuadratic (foldSource weighted) weighted] := by
  let S := CoverageReading.real E
  let p := foldSource weighted
  let v := logRadicalByDirectSlope p weighted
  let l := foldRealLogRule p weighted
  let z := logRadicalAtZeroQuadratic p weighted
  intro env t h
  have hx : p.x = "x" := by cases weighted <;> rfl
  let a := env "a"; let b := env "b"; let c := env "c"
  let d := env "d"; let e := env "e"; let f := env "f"
  let Q (y : ℝ) := a + b*y + c*y^2
  let U (y : ℝ) := d + e*y + f*Real.sqrt (Q y)
  let PW (y : ℝ) := (PowerExtension.realWithHeads E).powDefined (env "g"*y) (env "m")
  have hpow2 (y : ℝ) : ∃ n : ℤ, (2 : ℝ) = ↑n ∧ (n < 0 → y ≠ 0) :=
    ⟨2, by norm_num, by norm_num⟩
  have hF (y : ℝ) (hy : S.defined p (Function.update env p.x y) p.body) :
      0 ≤ Q y ∧ 0 < U y ∧ (weighted = true → PW y) := by
    rw [hx] at hy
    cases weighted <;> read_real_log [S, p, CoverageReading.real, Q, U, PW, a, b, c, d, e, f, hpow2 y] at hy ⊢
    · exact hy
    · exact ⟨hy.2.1, hy.2.2, hy.1⟩
  have hW (k : Condition) (hk : k ∈ logRadicalOrder weighted) : S.condition env k := by
    cases weighted
    · simp [logRadicalOrder] at hk
    · obtain rfl := List.mem_singleton.1 hk
      exact h.1 _ (by simp [p, foldSource, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted])
  by_cases hn : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0
  · by_cases ht : Q t = 0
    · obtain ⟨hc, hd, hcenter⟩ := real_log_fold_center (h.2.mono fun y hy => (hF y hy).1) ht hn
      have hs := hF t h.2.self_of_nhds
      have hlog : 0 < d + e*t := by simpa [U, ht] using hs.2.1
      refine ⟨l, by simp [l, p], ?_, by cases weighted <;> exact h.2⟩
      intro k hk
      have hk' : k ∈ foldCommonConditions ++ (if weighted then [.defined (foldWeight foldCenter)] else []) := hk
      rcases List.mem_append.1 hk' with hm | hm
      · simp only [foldCommonConditions, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · read_real_log [S, CoverageReading.real, a, b, c, hd, hpow2 (env "b")]
        · read_real_log [S, CoverageReading.real, c, hc]
        · read_real_log [S, CoverageReading.real, c, b, d, e, hc.ne', hcenter, hlog]
      · cases weighted
        · simp at hm
        · obtain rfl := List.mem_singleton.1 hm
          have hp := hs.2.2 rfl
          read_real_log [S, CoverageReading.real, PW, c, b, hc.ne', hcenter, hp]
          simpa [PW, PowerExtension.realWithHeads] using hp
    · refine ⟨v, by simp [v, p], ?_, ?_⟩
      · intro k hk
        have hk' : k ∈ logRadicalSimpleQ :: logRadicalOrder weighted := hk
        rcases List.mem_cons.1 hk' with rfl | hm
        · read_real_log [S, CoverageReading.real, logRadicalSimpleQ, a, b, c, hn]
        · exact hW k hm
      · have hQ : ContinuousAt Q t := by fun_prop
        filter_upwards [h.2, hQ.eventually_ne ht] with y hy hq
        refine ⟨hy, ?_⟩
        have hxx : v.x = "x" := hx
        rw [hxx]
        read_real_log [v, S, CoverageReading.real, logRadicalByDirectSlope, Q, a, b, c, hpow2 y, hq]
  · have ⟨ha, hb, hc⟩ : a = 0 ∧ b = 0 ∧ c = 0 := by simpa using hn
    have he : e = 0 := by
      have hh := h.1 (.eq (.app2 .add (.pow (.var "e") (.int 2))
          (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "f") (.int 2)))) (.int 0))
        (by cases weighted <;> simp [p, foldSource,
          rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
          rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted])
      simpa [S, CoverageReading.real, ConditionHoldsWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        Real.rpow_natCast, e, c, (show env "c" = 0 from hc)] using hh.2.2
    refine ⟨z, by simp [z, p], ?_, by cases weighted <;> exact h.2⟩
    intro k hk
    have hk' : k ∈ logRadicalZeroConditions weighted := hk
    rcases List.mem_append.1 hk' with hm | hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> read_real_log [S, CoverageReading.real, a, b, c, e, ha, hb, hc, he]
    · exact hW k hm


private theorem log_radical_real_source_inhabited (weighted : Bool) :
    ∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ), E.Admits HeadSemantics.real [] ∧
      (CoverageReading.real E).SourceAt (foldSource weighted) env t := by
  let env : String → ℝ := fun s => if s = "b" then 2 else if s = "d" then 3 else 1
  refine ⟨.none, env, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
  · intro c hc
    cases weighted
    · simp [foldSource, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted] at hc
      subst c
      norm_num [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        intValue?_eq_some_iff, Real.rpow_natCast]
    · simp [foldSource, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted] at hc
      rcases hc with rfl | rfl | rfl <;>
        norm_num [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env,
          FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
          intValue?_eq_some_iff, Real.rpow_natCast]
  · filter_upwards [euler_sample_real (1) (by norm_num)] with y ⟨hy, hq, hu⟩
    have hu' : 0 < 3 + y + Real.sqrt (1 + 2*y + y^2) := by simpa using hu
    have hq' : 0 ≤ 1 + 2 * y + y ^ 2 := by positivity
    cases weighted <;> read_real_log [CoverageReading.real, env, hy, hq', hu']

/-- Use the actual logarithmic slope rather than a discriminant-dependent rationalization. -/
def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByDirectSlope : CalculusRule :=
  { logRadicalByDirectSlope rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted false with
    id := "integration.rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByDirectSlope"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:16"
    result := foldS (foldM (logRadicalPrimitiveWeight false) (foldLog logRadicalU)) (foldV "I1")
    conditions := logRadicalSimpleQ :: logRadicalOrder false }

def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByDirectSlope.heads : List HeadSemantics := []

theorem rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByDirectSlope_holds_real :
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByDirectSlope.HoldsForAllExponentsWithHeads rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByDirectSlope.heads .real := log_radical_direct_real false

/-- With zero radicand and stationary affine argument, the logarithm is constant. -/
def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtZeroQuadratic : CalculusRule :=
  { logRadicalAtZeroQuadratic rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted false with
    id := "integration.rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtZeroQuadratic"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:16"
    shape := .antideriv
    conditions := logRadicalZeroConditions false }

theorem rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtZeroQuadratic_holds_real :
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtZeroQuadratic.HoldsForAllExponents .real := log_radical_zero_real false

theorem rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted_covered_by_variants_real :
    rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted.CoveredByVariants []
      [rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByDirectSlope,
       rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs,
       rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtZeroQuadratic] .real := by
  refine ⟨by simp, by decide, ?_, fun E _ => ?_⟩
  · exact log_radical_real_source_inhabited false
  · intro env x hx
    obtain ⟨v, hv, hp⟩ := log_radical_real_covers_at E false env x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByDirectSlope, List.mem_cons_self, hp⟩
    · exact ⟨rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs, List.mem_cons_of_mem _ (List.mem_cons_self ..), hp⟩
    · exact ⟨rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAtZeroQuadratic, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), hp⟩


/-- Use the actual logarithmic slope rather than a discriminant-dependent rationalization. -/
def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByDirectSlope : CalculusRule :=
  { logRadicalByDirectSlope rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted true with
    id := "integration.rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByDirectSlope"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:18"
    result := foldS (foldM (logRadicalPrimitiveWeight true) (foldLog logRadicalU)) (foldV "I1")
    conditions := logRadicalSimpleQ :: logRadicalOrder true }

def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByDirectSlope.heads : List HeadSemantics := []

theorem rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByDirectSlope_holds_real :
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByDirectSlope.HoldsForAllExponentsWithHeads rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByDirectSlope.heads .real := log_radical_direct_real true

/-- With zero radicand and stationary affine argument, the logarithm is constant. -/
def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtZeroQuadratic : CalculusRule :=
  { logRadicalAtZeroQuadratic rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted true with
    id := "integration.rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtZeroQuadratic"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:18"
    shape := .antideriv
    conditions := logRadicalZeroConditions true }

theorem rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtZeroQuadratic_holds_real :
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtZeroQuadratic.HoldsForAllExponents .real := log_radical_zero_real true

theorem rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted_covered_by_variants_real :
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted.CoveredByVariants []
      [rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByDirectSlope,
       rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs,
       rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtZeroQuadratic] .real := by
  refine ⟨by simp, by decide, ?_, fun E _ => ?_⟩
  · exact log_radical_real_source_inhabited true
  · intro env x hx
    obtain ⟨v, hv, hp⟩ := log_radical_real_covers_at E true env x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByDirectSlope, List.mem_cons_self, hp⟩
    · exact ⟨rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs, List.mem_cons_of_mem _ (List.mem_cons_self ..), hp⟩
    · exact ⟨rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAtZeroQuadratic, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)), hp⟩

end OSR.Rubi
