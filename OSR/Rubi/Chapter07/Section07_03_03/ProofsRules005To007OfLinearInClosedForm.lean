module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03.StatedRules005To008
public import OSR.Toolkit.PolyLog
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PolyLogArcs
import OSR.Toolkit.PolyLogArctanh
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: proofs (core v2 layout, docs/core-v2.md)

`(a + b arctanh (c x))^p / (d + e x)` for `p = 2` and `p = 3`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- The denominators of the two rules are not zero, and their logarithms and polylogarithms have a
value. -/
def Section07_03_03.HasShiftedLogarithmValuesAt (I : FieldInterpretation 𝕜) (D : Set 𝕜) (c d e x : 𝕜) : Prop :=
  (c * d + e ≠ 0 ∧ c * d - e ≠ 0) ∧ 1 + c * x ≠ 0 ∧
    (I.lnDefined (2 * (1 + c * x)⁻¹) ∧ 1 + -(2 * (1 + c * x)⁻¹) ∈ D) ∧
    I.lnDefined (2 * c * (d + e * x) * ((1 + c * x)⁻¹ * (c * d + e)⁻¹)) ∧
      1 + -(2 * c * (d + e * x) * ((1 + c * x)⁻¹ * (c * d + e)⁻¹)) ∈ D

/-- What the condition `c² d² > e²` gives where `arctanh (c x)` is defined. -/
def Section07_03_03.HasShiftedLogarithmValuesWhereArctanhDefined (I : FieldInterpretation 𝕜) (D : Set 𝕜) : Prop :=
  ∀ c d e x, I.lt (e ^ 2) (c ^ 2 * d ^ 2) → I.fnDefined .arctanh (c * x) → HasShiftedLogarithmValuesAt I D c d e x

theorem Section07_03_03.hasShiftedLogarithmValuesWhereArctanhDefined_real (E : HeadInterpretation ℝ) :
    HasShiftedLogarithmValuesWhereArctanhDefined (FieldInterpretation.real.withHeadInterpretation E) {x | x < 1} := fun c d e x h h1 => by
  have h : e ^ 2 < c ^ 2 * d ^ 2 := h
  obtain ⟨h1, h2⟩ : -1 < c * x ∧ c * x < 1 := h1
  obtain ⟨h3, h4, h5, h6⟩ := linear_ratio_argument_pos_real h h1 h2
  exact ⟨⟨h3, h4⟩, by linarith, ⟨h5, show _ < _ by linarith⟩, h6, show _ < _ by linarith⟩

/-- RUBI 7.3.1 #13 at a point near which its logarithms and polylogarithms have a value. -/
theorem rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm_result_hasDerivAt_integrand [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) (pl : PolyLogDerivativeLaws I Lis DLis)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z) {env : String → 𝕜} {t : 𝕜}
    (hc : env "c" ≠ 0) (he : env "e" ≠ 0)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.body)
    (hh : ∀ᶠ v in 𝓝 t, Section07_03_03.HasShiftedLogarithmValuesAt I DLis (env "c") (env "d") (env "e") v) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.body) t := by
  simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨ha, hq⟩ := hF
  obtain ⟨⟨m1, m2⟩, n1, ⟨l1, j1⟩, l2, j2⟩ := hh.self_of_nhds
  have n2 : 1 - c * t ≠ 0 := fun h => ic.arctanh_ne _ ha.self_of_nhds (by
    linear_combination (1 + c * t) * h)
  refine ⟨?_, ?_⟩
  · have g1 : ∀ᶠ v in 𝓝 t, ¬1 + c * v = 0 ∨ P.powDefined (1 + c * v) (-1) :=
      hh.mono fun _ h => .inl h.2.1
    have g2 := hh.mono fun _ h => h.2.2.1.1
    have g3 := hh.mono fun _ h => h.2.2.1.2
    have g4 := hh.mono fun _ h => h.2.2.2.1
    have g5 := hh.mono fun _ h => h.2.2.2.2
    have g6 : ∀ᶠ v in 𝓝 t, ¬c * d + e = 0 ∧ ¬1 + c * v = 0 ∨
        P.powDefined ((c * d + e) * (1 + c * v)) (-1) := hh.mono fun _ h => .inl ⟨m1, h.2.1⟩
    repeat' apply And.intro
    all_goals first | assumption | exact .inl he
  have hA : HasDerivAt (fun v => a + b * I.fn .arctanh (c * v)) (b * (c * (1 - (c * t) ^ 2)⁻¹)) t :=
    (((hasDerivAt_arctanh_const_mul ic ha.self_of_nhds).2.const_mul b).const_add a).congr_deriv (by
      rw [show c ^ 2 * t ^ 2 - 1 ^ 2 = -(1 - (c * t) ^ 2) by ring, inv_neg]; ring)
  have e0 : ∀ v, 2 * c * (1 + 0 * v) * ((1 + c * v)⁻¹ * (c * 1 + 0)⁻¹) = 2 * (1 + c * v)⁻¹ :=
    fun v => by
      simp only [mul_one, zero_mul, add_zero]
      linear_combination 2 * (1 + c * v)⁻¹ * mul_inv_cancel₀ hc
  obtain ⟨k1, k2, k3⟩ := hasDerivAt_ln_linear_ratio_and_complement (d := 1) (e := 0) hln n1 n2 (by simpa using hc)
    (by simpa using hc) (by rw [e0]; exact l1)
  simp only [e0] at k1 k2 k3
  obtain ⟨k4, k5, k6⟩ := hasDerivAt_ln_linear_ratio_and_complement hln n1 n2 m1 m2 l2
  have e2 : ∀ z : 𝕜, 1 - (1 + -z) = z := fun z => by ring
  have H1 := pl.hasDerivAt_sq_mul_ln_polyLog_sum hA j1 k1 k2 (by rw [e2]) k3
  have H2 := pl.hasDerivAt_sq_mul_ln_polyLog_sum hA j2 k4 k5 (by rw [e2]) k6
  refine (((H1.fun_sub H2).mul_const e⁻¹).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · have h1 : e * e⁻¹ = 1 := mul_inv_cancel₀ he
    linear_combination (a + b * I.fn .arctanh (c * t)) ^ 2 * (d + e * t)⁻¹ * h1
  · ring

/-- RUBI 7.3.1 #13 with the added condition, in any interpretation with these laws. -/
theorem rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (hs : Section07_03_03.HasShiftedLogarithmValuesWhereArctanhDefined I DLis)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormNondegenerate.conditions rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormNondegenerate.body
      rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormNondegenerate.result := by
  intro env hcs t hF
  refine rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm_result_hasDerivAt_integrand K ic pl hln (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormNondegenerate]))
    (ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormNondegenerate])) hF (hF.mono fun v h => ?_)
  simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at hcs h
  exact hs _ _ _ v hcs.2.2.2.2.2 h.1

/-- RUBI 7.3.1 #13 with the added condition, over ℝ. -/
theorem rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormNondegenerate.heads
    rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormNondegenerate.heads, rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.heads, Heads.polyLog],
    fun E hE => rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormNondegenerate.heads, rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.heads])))
      (Section07_03_03.hasShiftedLogarithmValuesWhereArctanhDefined_real E)
      fun z hz => ⟨(show 0 < z from hz).ne', Real.hasDerivAt_log (show 0 < z from hz).ne'⟩⟩

/-- RUBI 7.3.1 #15 at a point near which its logarithms and polylogarithms have a value. -/
theorem rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm_result_hasDerivAt_integrand [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) (pl : PolyLogDerivativeLaws I Lis DLis)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z) {env : String → 𝕜} {t : 𝕜}
    (hc : env "c" ≠ 0) (he : env "e" ≠ 0)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.body)
    (hh : ∀ᶠ v in 𝓝 t, Section07_03_03.HasShiftedLogarithmValuesAt I DLis (env "c") (env "d") (env "e") v) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.body) t := by
  have pow3 : ∀ x, P.pow x 3 = x ^ 3 := fun x => by
    have := K.pow_int x 3
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom,
    K.pow_neg_one, K.pow_two, pow3] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨ha, hq⟩ := hF
  obtain ⟨⟨m1, m2⟩, n1, ⟨l1, j1⟩, l2, j2⟩ := hh.self_of_nhds
  have n2 : 1 - c * t ≠ 0 := fun h => ic.arctanh_ne _ ha.self_of_nhds (by
    linear_combination (1 + c * t) * h)
  refine ⟨?_, ?_⟩
  · have g1 : ∀ᶠ v in 𝓝 t, ¬1 + c * v = 0 ∨ P.powDefined (1 + c * v) (-1) :=
      hh.mono fun _ h => .inl h.2.1
    have g2 := hh.mono fun _ h => h.2.2.1.1
    have g3 := hh.mono fun _ h => h.2.2.1.2
    have g4 := hh.mono fun _ h => h.2.2.2.1
    have g5 := hh.mono fun _ h => h.2.2.2.2
    have g6 : ∀ᶠ v in 𝓝 t, ¬c * d + e = 0 ∧ ¬1 + c * v = 0 ∨
        P.powDefined ((c * d + e) * (1 + c * v)) (-1) := hh.mono fun _ h => .inl ⟨m1, h.2.1⟩
    repeat' apply And.intro
    all_goals first | assumption | exact .inl he
  have hA : HasDerivAt (fun v => a + b * I.fn .arctanh (c * v)) (b * (c * (1 - (c * t) ^ 2)⁻¹)) t :=
    (((hasDerivAt_arctanh_const_mul ic ha.self_of_nhds).2.const_mul b).const_add a).congr_deriv (by
      rw [show c ^ 2 * t ^ 2 - 1 ^ 2 = -(1 - (c * t) ^ 2) by ring, inv_neg]; ring)
  have e0 : ∀ v, 2 * c * (1 + 0 * v) * ((1 + c * v)⁻¹ * (c * 1 + 0)⁻¹) = 2 * (1 + c * v)⁻¹ :=
    fun v => by
      simp only [mul_one, zero_mul, add_zero]
      linear_combination 2 * (1 + c * v)⁻¹ * mul_inv_cancel₀ hc
  obtain ⟨k1, k2, k3⟩ := hasDerivAt_ln_linear_ratio_and_complement (d := 1) (e := 0) hln n1 n2 (by simpa using hc)
    (by simpa using hc) (by rw [e0]; exact l1)
  simp only [e0] at k1 k2 k3
  obtain ⟨k4, k5, k6⟩ := hasDerivAt_ln_linear_ratio_and_complement hln n1 n2 m1 m2 l2
  have e2 : ∀ z : 𝕜, 1 - (1 + -z) = z := fun z => by ring
  have H1 := pl.hasDerivAt_cube_mul_ln_polyLog_sum hA j1 k1 k2 (by rw [e2]) k3
  have H2 := pl.hasDerivAt_cube_mul_ln_polyLog_sum hA j2 k4 k5 (by rw [e2]) k6
  refine (((H1.fun_sub H2).mul_const e⁻¹).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · have h1 : e * e⁻¹ = 1 := mul_inv_cancel₀ he
    linear_combination (a + b * I.fn .arctanh (c * t)) ^ 3 * (d + e * t)⁻¹ * h1
  · ring

/-- RUBI 7.3.1 #15 with the added condition, in any interpretation with these laws. -/
theorem rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (pl : PolyLogDerivativeLaws I Lis DLis) (hs : Section07_03_03.HasShiftedLogarithmValuesWhereArctanhDefined I DLis)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormNondegenerate.conditions rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormNondegenerate.body
      rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormNondegenerate.result := by
  intro env hcs t hF
  refine rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm_result_hasDerivAt_integrand K ic pl hln (ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormNondegenerate]))
    (ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormNondegenerate])) hF (hF.mono fun v h => ?_)
  simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at hcs h
  exact hs _ _ _ v hcs.2.2.2.2.2 h.1

/-- RUBI 7.3.1 #15 with the added condition, over ℝ. -/
theorem rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormNondegenerate.heads
    rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormNondegenerate.heads, rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.heads, Heads.polyLog],
    fun E hE => rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (inverseFunctionDerivativeLaws_realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormNondegenerate.heads, rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.heads])))
      (Section07_03_03.hasShiftedLogarithmValuesWhereArctanhDefined_real E)
      fun z hz => ⟨(show 0 < z from hz).ne', Real.hasDerivAt_log (show 0 < z from hz).ne'⟩⟩

end

end OSR.Rubi
