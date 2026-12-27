module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.RePolyLog
public import OSR.Rubi.Chapter07.Section07_03_03.StatedRules005To008
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.PolyLogArcs
import OSR.Toolkit.PolyLogArctanh
import OSR.Toolkit.RePolyLogArctanh

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: `(a + b arctanh(c x))^p/(d + e x)` on its whole real domain (core v2 layout, docs/core-v2.md)

RUBI's result contains `ln(y)` and `PolyLog[n, 1 - y]` with `y = 2 c (d + e x)/((c d + e) (1 + c x))`.
Over ℝ they have a value for `y > 0` only. With `ln|y|` and the real part of the polylogarithm the formula
holds wherever the integrand has a value: there `y ≠ 0`, because `d + e x ≠ 0`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm` over ℝ with `ln|y|` and the real part of `PolyLog[n, 1 - y]`. -/
def rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormCorrected : CalculusRule := {rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm with
  id := rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm.id ++ "Corrected"
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2)) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))
  offCutReal := []
  offCutComplex := []}

noncomputable def rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormCorrected.heads : List HeadSemantics := [OSR.Heads.polyLog, OSR.Heads.rePolyLog]

theorem rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormCorrected.heads rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormCorrected.heads, Heads.polyLog, Heads.rePolyLog],
    fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have ic := inverseFunctionDerivativeLaws_realWithHeads E
  have pl := PolyLogDerivativeLaws.real (E := E) fun h hm => hE h (by
    rw [List.mem_singleton.1 hm]
    exact List.mem_cons_self)
  have rl := rePolyLogHeadHasItsMeaning_of_mem (by simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormCorrected.heads]) hE
  have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormCorrected, rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm])
  have he := ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormCorrected, rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm])
  have h2 : env "c" ^ 2 * env "d" ^ 2 - env "e" ^ 2 ≠ 0 := by
    have := hcs _ (by simp only [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormCorrected, rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm]; exact List.mem_cons_self)
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, sub_eq_add_neg] using this
  simp [rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedFormCorrected, rubi07_03_03Rule005SquareOfLinearInArctanhOverLinearClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, rl.head, rl.dom,
    K.pow_neg_one, K.pow_two, abs_defined_real, ln_abs_real, ln_defined_abs_real] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨ha, hq⟩ := hF
  have hq := hq.mono fun v h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have m1 : c * d + e ≠ 0 := fun h => h2 (by linear_combination (c * d - e) * h)
  have m2 : c * d - e ≠ 0 := fun h => h2 (by linear_combination (c * d + e) * h)
  have hh : ∀ᶠ v in 𝓝 t, 0 < 1 + c * v ∧ 0 < 1 - c * v := ha.mono fun v h => by
    have h : -1 < c * v ∧ c * v < 1 := h
    constructor <;> linarith [h.1, h.2]
  have hy : ∀ᶠ v in 𝓝 t, 2 * c * (d + e * v) * ((1 + c * v)⁻¹ * (c * d + e)⁻¹) ≠ 0 :=
    (hh.and hq).mono fun v h => mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) h.2)
      (mul_ne_zero (inv_ne_zero h.1.1.ne') (inv_ne_zero m1))
  obtain ⟨n1, n2⟩ := hh.self_of_nhds
  have l1 : ∀ v, 0 < 1 + c * v → 0 < 2 * (1 + c * v)⁻¹ := fun v h => by positivity
  refine ⟨?_, ?_⟩
  · have g1 : ∀ᶠ v in 𝓝 t, ¬1 + c * v = 0 ∨ (PowerExtension.realWithHeads E).powDefined (1 + c * v) (-1) :=
      hh.mono fun _ h => .inl h.1.ne'
    have g2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).lnDefined (2 * (1 + c * v)⁻¹) :=
      hh.mono fun v h => l1 v h.1
    have g3 := hh.mono fun _ h => h.1
    have g4 := hh.mono fun _ h => h.1.ne'
    have g5 : ∀ᶠ v in 𝓝 t, ¬c * d + e = 0 ∧ ¬1 + c * v = 0 ∨
        (PowerExtension.realWithHeads E).powDefined ((c * d + e) * (1 + c * v)) (-1) :=
      hh.mono fun _ h => .inl ⟨m1, h.1.ne'⟩
    repeat' apply And.intro
    all_goals first | assumption | exact .inl he
  have hA : HasDerivAt (fun v => a + b * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (c * v))
      (b * (c * (1 - (c * t) ^ 2)⁻¹)) t :=
    (((hasDerivAt_arctanh_const_mul ic ha.self_of_nhds).2.const_mul b).const_add a).congr_deriv (by
      rw [show c ^ 2 * t ^ 2 - 1 ^ 2 = -(1 - (c * t) ^ 2) by ring, inv_neg]; ring)
  have e0 : ∀ v, 2 * c * (1 + 0 * v) * ((1 + c * v)⁻¹ * (c * 1 + 0)⁻¹) = 2 * (1 + c * v)⁻¹ :=
    fun v => by
      simp only [mul_one, zero_mul, add_zero]
      linear_combination 2 * (1 + c * v)⁻¹ * mul_inv_cancel₀ hc
  obtain ⟨k1, k2, k3⟩ := hasDerivAt_log_linear_ratio_and_complement_real (d := 1) (e := 0) n1.ne' n2.ne' (by simpa using hc)
    (by simpa using hc) (by rw [e0]; exact (l1 t n1).ne')
  simp only [e0] at k1 k2 k3
  obtain ⟨k4, k5, k6⟩ := hasDerivAt_log_linear_ratio_and_complement_real n1.ne' n2.ne' m1 m2 hy.self_of_nhds
  have e2 : ∀ z : ℝ, 1 - (1 + -z) = z := fun z => by ring
  have H1 := pl.hasDerivAt_sq_mul_ln_polyLog_sum hA (show 1 + -(2 * (1 + c * t)⁻¹) < 1 by linarith [l1 t n1]) k1 k2
    (by rw [e2]; rfl) k3
  have H2 := hasDerivAt_arctanh_sq_rePolyLog_primitive hA (fun h => hy.self_of_nhds (by linear_combination -h)) k4 k5
    (by rw [e2]) k6
  refine (((H1.fun_sub H2).mul_const e⁻¹).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · have h1 : e * e⁻¹ = 1 := mul_inv_cancel₀ he
    linear_combination (a + b * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (c * t)) ^ 2 * (d + e * t)⁻¹ * h1
  · simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    ring

/-- `rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm` over ℝ with `ln|y|` and the real part of `PolyLog[n, 1 - y]`. -/
def rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormCorrected : CalculusRule := {rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm with
  id := rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm.id ++ "Corrected"
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 3))) (.app1 .ln (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "b") (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "b") (.int 3))) (.head ⟨"rubi1", "PolyLog"⟩ (.args [(.int 4), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 4) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 3)) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.int 2))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.var "b") (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.var "b") (.int 3))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 4), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 4) (.var "e")) (.int (-1)))))
  offCutReal := []
  offCutComplex := []}

noncomputable def rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormCorrected.heads : List HeadSemantics := [OSR.Heads.polyLog, OSR.Heads.rePolyLog]

theorem rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormCorrected.heads rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormCorrected .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormCorrected.heads, Heads.polyLog, Heads.rePolyLog],
    fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have ic := inverseFunctionDerivativeLaws_realWithHeads E
  have pl := PolyLogDerivativeLaws.real (E := E) fun h hm => hE h (by
    rw [List.mem_singleton.1 hm]
    exact List.mem_cons_self)
  have rl := rePolyLogHeadHasItsMeaning_of_mem (by simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormCorrected.heads]) hE
  have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormCorrected, rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm])
  have he := ne_zero_of_conditionHoldsWithPowers hcs "e" (by simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormCorrected, rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm])
  have h2 : env "c" ^ 2 * env "d" ^ 2 - env "e" ^ 2 ≠ 0 := by
    have := hcs _ (by simp only [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormCorrected, rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm]; exact List.mem_cons_self)
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, sub_eq_add_neg] using this
  have pow3 : ∀ x, (PowerExtension.realWithHeads E).pow x 3 = x ^ 3 := fun x => by
    have := K.pow_int x 3
    push_cast at this
    exact this.trans (by norm_cast)
  simp [rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedFormCorrected, rubi07_03_03Rule007CubeOfLinearInArctanhOverLinearClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, pl.head, pl.dom, rl.head, rl.dom,
    K.pow_neg_one, K.pow_two, pow3, abs_defined_real, ln_abs_real, ln_defined_abs_real] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨ha, hq⟩ := hF
  have hq := hq.mono fun v h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have m1 : c * d + e ≠ 0 := fun h => h2 (by linear_combination (c * d - e) * h)
  have m2 : c * d - e ≠ 0 := fun h => h2 (by linear_combination (c * d + e) * h)
  have hh : ∀ᶠ v in 𝓝 t, 0 < 1 + c * v ∧ 0 < 1 - c * v := ha.mono fun v h => by
    have h : -1 < c * v ∧ c * v < 1 := h
    constructor <;> linarith [h.1, h.2]
  have hy : ∀ᶠ v in 𝓝 t, 2 * c * (d + e * v) * ((1 + c * v)⁻¹ * (c * d + e)⁻¹) ≠ 0 :=
    (hh.and hq).mono fun v h => mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) h.2)
      (mul_ne_zero (inv_ne_zero h.1.1.ne') (inv_ne_zero m1))
  obtain ⟨n1, n2⟩ := hh.self_of_nhds
  have l1 : ∀ v, 0 < 1 + c * v → 0 < 2 * (1 + c * v)⁻¹ := fun v h => by positivity
  refine ⟨?_, ?_⟩
  · have g1 : ∀ᶠ v in 𝓝 t, ¬1 + c * v = 0 ∨ (PowerExtension.realWithHeads E).powDefined (1 + c * v) (-1) :=
      hh.mono fun _ h => .inl h.1.ne'
    have g2 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).lnDefined (2 * (1 + c * v)⁻¹) :=
      hh.mono fun v h => l1 v h.1
    have g3 := hh.mono fun _ h => h.1
    have g4 := hh.mono fun _ h => h.1.ne'
    have g5 : ∀ᶠ v in 𝓝 t, ¬c * d + e = 0 ∧ ¬1 + c * v = 0 ∨
        (PowerExtension.realWithHeads E).powDefined ((c * d + e) * (1 + c * v)) (-1) :=
      hh.mono fun _ h => .inl ⟨m1, h.1.ne'⟩
    repeat' apply And.intro
    all_goals first | assumption | exact .inl he
  have hA : HasDerivAt (fun v => a + b * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (c * v))
      (b * (c * (1 - (c * t) ^ 2)⁻¹)) t :=
    (((hasDerivAt_arctanh_const_mul ic ha.self_of_nhds).2.const_mul b).const_add a).congr_deriv (by
      rw [show c ^ 2 * t ^ 2 - 1 ^ 2 = -(1 - (c * t) ^ 2) by ring, inv_neg]; ring)
  have e0 : ∀ v, 2 * c * (1 + 0 * v) * ((1 + c * v)⁻¹ * (c * 1 + 0)⁻¹) = 2 * (1 + c * v)⁻¹ :=
    fun v => by
      simp only [mul_one, zero_mul, add_zero]
      linear_combination 2 * (1 + c * v)⁻¹ * mul_inv_cancel₀ hc
  obtain ⟨k1, k2, k3⟩ := hasDerivAt_log_linear_ratio_and_complement_real (d := 1) (e := 0) n1.ne' n2.ne' (by simpa using hc)
    (by simpa using hc) (by rw [e0]; exact (l1 t n1).ne')
  simp only [e0] at k1 k2 k3
  obtain ⟨k4, k5, k6⟩ := hasDerivAt_log_linear_ratio_and_complement_real n1.ne' n2.ne' m1 m2 hy.self_of_nhds
  have e2 : ∀ z : ℝ, 1 - (1 + -z) = z := fun z => by ring
  have H1 := pl.hasDerivAt_cube_mul_ln_polyLog_sum hA (show 1 + -(2 * (1 + c * t)⁻¹) < 1 by linarith [l1 t n1]) k1 k2
    (by rw [e2]; rfl) k3
  have H2 := hasDerivAt_arctanh_cube_rePolyLog_primitive hA (fun h => hy.self_of_nhds (by linear_combination -h)) k4 k5
    (by rw [e2]) k6
  refine (((H1.fun_sub H2).mul_const e⁻¹).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · have h1 : e * e⁻¹ = 1 := mul_inv_cancel₀ he
    linear_combination (a + b * (FieldInterpretation.real.withHeadInterpretation E).fn .arctanh (c * t)) ^ 3 * (d + e * t)⁻¹ * h1
  · simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
    ring

end

end OSR.Rubi
