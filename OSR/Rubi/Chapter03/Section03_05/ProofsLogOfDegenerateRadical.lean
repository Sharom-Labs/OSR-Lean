module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
import OSR.FractionalPower.Functions
import OSR.FractionalPower.WithExt

@[expose] public noncomputable section

/-! # Logarithms of an affine function plus the square root of a monomial -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The source argument `d + e x + f √(a + c x²)`. -/
def logRootArgument : Expr :=
  .app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
    (.app2 .mul (.var "f") (.app2 .root (.app2 .add (.var "a")
      (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)))

/-- The derivative correction multiplied by `x`, after cancellation at `a = 0`. -/
def logRootRatio : Expr :=
  .app2 .mul (.app2 .add logRootArgument (.app1 .neg (.var "d")))
    (.pow logRootArgument (.int (-1)))

private def logRootValue (c d e f x : ℝ) : ℝ := d + e * x + f * √(c * x ^ 2)

private theorem hasDerivAt_mul_log_root {V : ℝ → ℝ} {c d e f t v' k : ℝ}
    (hv : HasDerivAt V v' t) (hV : V t = k * t) (ht : 0 < logRootValue c d e f t) :
    HasDerivAt (fun x => V x * Real.log (logRootValue c d e f x))
      (v' * Real.log (logRootValue c d e f t) + k * (logRootValue c d e f t - d) *
        (logRootValue c d e f t)⁻¹) t := by
  have hs (x : ℝ) : logRootValue c d e f x = d + e * x + f * (√c * |x|) := by
    rw [logRootValue, Real.sqrt_mul' c (sq_nonneg x), Real.sqrt_sq_eq_abs]
  let target := v' * Real.log (logRootValue c d e f t) + k * (logRootValue c d e f t - d) *
    (logRootValue c d e f t)⁻¹
  have branch (j : ℝ) (s : Set ℝ) (hEq : ∀ x ∈ s, logRootValue c d e f x = d + j * x)
      (hmem : t ∈ s) : HasDerivWithinAt (fun x => V x * Real.log (logRootValue c d e f x)) target s t := by
    have hpos : 0 < d + j * t := hEq t hmem ▸ ht
    have hD : HasDerivAt (fun x => d + j * x) j t := by simpa using ((hasDerivAt_id' t).const_mul j).const_add d
    have hL : HasDerivAt (fun x => Real.log (d + j * x)) ((d + j * t)⁻¹ * j) t :=
      hasDerivAt_fun_comp (f := fun x => d + j * x) (Real.hasDerivAt_log hpos.ne') hD
    have h := (hv.fun_mul hL).congr_deriv (g' := target) (by
      dsimp [target]; rw [hEq t hmem, hV]; ring)
    exact h.hasDerivWithinAt.congr_of_mem (fun x hx => by rw [hEq x hx]) hmem
  have hp (x : ℝ) (hx : x ∈ Set.Ici (0 : ℝ)) : logRootValue c d e f x = d + (e + f * √c) * x := by
    rw [hs, abs_of_nonneg hx]; ring
  have hn (x : ℝ) (hx : x ∈ Set.Iic (0 : ℝ)) : logRootValue c d e f x = d + (e - f * √c) * x := by
    rw [hs, abs_of_nonpos hx]; ring
  rcases lt_trichotomy t 0 with h | rfl | h
  · exact (branch _ _ hn h.le).hasDerivAt (Iic_mem_nhds h)
  · rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact (branch _ _ hn le_rfl).union (branch _ _ hp le_rfl)
  · exact (branch _ _ hp h.le).hasDerivAt (Ici_mem_nhds h)

/-- At `a = 0` the correction is `(w-d)/w`, where `w` is the logarithm's argument. -/
def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant : CalculusRule :=
  { rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction with
    id := "integration.rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant"
    result := .app2 .add (.app2 .mul (.var "x") (.app1 .ln logRootArgument)) (.app1 .neg (.var "I1"))
    integrals := [("I1", logRootRatio)]
    offCutComplex := []
    description := "Integrate by parts with the regular correction (w-d)/w at zero radicand constant"
    conditions := [.eq (.var "a") (.int 0)] }

def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.heads : List HeadSemantics := []

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.heads rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.heads], fun E _ env hc t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant,
    rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, logRootRatio, logRootArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues,
    K.pow_two, K.pow_neg_one, -eventually_and] at hc hF ⊢
  rw [hc] at hF ⊢
  simp only [zero_add] at hF ⊢
  refine ⟨hF.mono (fun x hx => ⟨hx.1, .inl (ne_of_gt hx.2)⟩), fun Φ hΦ => ⟨hF, ?_⟩⟩
  have h := hasDerivAt_mul_log_root (V := id) (hasDerivAt_id' t) (k := 1) (by simp)
    (show 0 < logRootValue (env "c") (env "d") (env "e") (env "f") t from hF.self_of_nhds.2)
  simp only [logRootValue, id_eq] at h
  simp only [show ∀ z, (FieldInterpretation.real.withHeadInterpretation E).root z 2 = Real.sqrt z from fun _ => rfl,
    show (FieldInterpretation.real.withHeadInterpretation E).ln = Real.log from rfl] at hΦ ⊢
  exact (h.fun_sub hΦ).congr_deriv (by ring)

/-- The monomial weight remains in both the boundary term and the regular correction. -/
def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant : CalculusRule :=
  let weight := Expr.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")
  let scale := Expr.pow (.app2 .add (.var "m") (.int 1)) (.int (-1))
  { rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction with
    id := "integration.rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant"
    result := .app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") weight) scale) (.app1 .ln logRootArgument))
      (.app1 .neg (.var "I1"))
    integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul weight scale)
      (.app2 .add logRootArgument (.app1 .neg (.var "d")))) (.pow logRootArgument (.int (-1))))]
    offCutComplex := []
    description := "Integrate by parts with the weighted regular correction at zero radicand constant"
    conditions := [.eq (.var "a") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.heads : List HeadSemantics := []

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.heads rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.heads], fun E _ env hc t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant,
    rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction, logRootRatio, logRootArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues,
    K.pow_two, K.pow_neg_one, -eventually_and] at hc hF ⊢
  obtain ⟨ha, hm⟩ := hc
  rw [ha] at hF ⊢
  simp only [zero_add] at hF ⊢
  have ht := hF.self_of_nhds
  have hT := K.hasDerivAt_affine_pow_div (a := 0) (b := env "g") (t := t) (p := env "m") (by simpa using ht.1)
  simp only [zero_add] at hT
  let P := PowerExtension.realWithHeads E
  let W : ℝ → ℝ := fun x => P.pow (env "g" * x) (env "m")
  change HasDerivAt W _ t at hT
  have tg0 := K.ne_zero _ _ ht.1
  have hV : HasDerivAt (fun x => (x * W x) * (env "m" + 1)⁻¹) (W t) t := by
    refine (((hasDerivAt_id' t).fun_mul hT).mul_const _).congr_deriv ?_
    simp only [← show W t = (PowerExtension.realWithHeads E).pow (env "g" * t) (env "m") from rfl]
    field_simp [left_ne_zero_of_mul tg0, right_ne_zero_of_mul tg0, hm]
    ring
  have h := hasDerivAt_mul_log_root hV (k := W t * (env "m" + 1)⁻¹) (by ring)
    (show 0 < logRootValue (env "c") (env "d") (env "e") (env "f") t from ht.2.2)
  refine ⟨hF.mono (fun x hx => ⟨⟨⟨hx.1, .inl hm⟩, hx.2.1⟩, hx.2.1, .inl (ne_of_gt hx.2.2)⟩), fun Φ hΦ =>
    ⟨hF.mono (fun x hx => ⟨⟨hx.1, .inl hm⟩, hx.2⟩), ?_⟩⟩
  simp only [show ∀ z, (FieldInterpretation.real.withHeadInterpretation E).root z 2 = Real.sqrt z from fun _ => rfl,
    show (FieldInterpretation.real.withHeadInterpretation E).ln = Real.log from rfl] at hΦ ⊢
  simp only [logRootValue, W, P] at h
  exact (h.fun_sub hΦ).congr_deriv (by ring)

/-- The same real reduction for the older list entry. -/
def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant : CalculusRule :=
  { rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy with
    id := "integration.rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant"
    result := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.result
    integrals := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.integrals
    offCutComplex := []
    description := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.description
    conditions := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.conditions }

def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant.heads : List HeadSemantics := []

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant.heads rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant .real :=
  rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant_holds_real

/-- The same real reduction for the older list entry. -/
def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant : CalculusRule :=
  { rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy with
    id := "integration.rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant"
    result := rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.result
    integrals := rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.integrals
    offCutComplex := []
    description := rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.description
    conditions := rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant.conditions }

def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant.heads : List HeadSemantics := []

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant.heads rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant .real :=
  rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant_holds_real

def zeroRadicalSampleEnv (s : String) : ℝ := if s = "a" then 0 else 1

private theorem root_sample_near_one : ∀ᶠ x : ℝ in 𝓝 1,
    0 < x ∧ 0 ≤ x ^ 2 ∧ 0 < 1 + x + Real.sqrt (x ^ 2) := by
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
  change 0 < x at hx
  exact ⟨hx, sq_nonneg _, by linarith [Real.sqrt_nonneg (x ^ 2)]⟩

/-- At the sample, the real integrands are defined near 1 and the new conditions hold. -/
def ZeroRadicalLogInstance (r : CalculusRule) : Prop :=
  let I := FieldInterpretation.real.withHeadInterpretation HeadInterpretation.none
  let P := PowerExtension.realWithHeads HeadInterpretation.none
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P zeroRadicalSampleEnv c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers I P (Function.update zeroRadicalSampleEnv "x" x) r.body

macro "real_zero_radical_sample" "[" r:Lean.Parser.Tactic.simpLemma "," o:Lean.Parser.Tactic.simpLemma "]" : tactic => `(tactic|
  norm_num [ZeroRadicalLogInstance, $r, $o, zeroRadicalSampleEnv,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, PowerExtension.realWithHeads, Function.update, intValue?_eq_some_iff, -eventually_and])

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant_instance :
    ZeroRadicalLogInstance rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant := by
  real_zero_radical_sample [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction]
  filter_upwards [root_sample_near_one] with x hx
  exact ⟨hx.2.1, hx.2.2⟩

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant_instance :
    ZeroRadicalLogInstance rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant :=
  rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant_instance

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant_instance :
    ZeroRadicalLogInstance rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant := by
  real_zero_radical_sample [rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction]
  filter_upwards [root_sample_near_one] with x hx
  exact ⟨.inl hx.1, hx.2.1, hx.2.2⟩

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant_instance :
    ZeroRadicalLogInstance rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyZeroRadicandConstant :=
  rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant_instance

end OSR.Rubi
