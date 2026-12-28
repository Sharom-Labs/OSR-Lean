module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
public import OSR.Rubi.Chapter08.Section08_09.StatedRules014To042
public import OSR.Toolkit.BranchCuts
import OSR.FractionalPower.PrincipalValues.Transfer
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_03.Lemmas
import OSR.Rubi.Chapter08.Section08_06.Lemmas
import OSR.Rubi.Chapter08.Section08_09.Lemmas
import OSR.Rubi.Chapter08.Section08_09.ProofsRules014To042InClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 8.9 over ℂ: results with `ExpIntegralEi`, `Gamma[s, z]`, and `ln` of `ProductLog`

The integrand has a value where the argument of the function in the result is a negative real number.
There the result has no value, or jumps, so these points are left out (`offCutComplex`).  They contain
no open set, because the product logarithm is constant near no point (`HasNonzeroDerivativeNear.productLog`). -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem Section08_09.cpow_ne_zero_of {u : ℂ} (hu : u ≠ 0) (p : ℂ) : u ^ p ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero hu]
  exact Complex.exp_ne_zero _

private theorem Section08_09.complex_pow (u p : ℂ) : PowerExtension.complex.pow u p = u ^ p := rfl

private theorem Section08_09.withHeadInterpretation_exp (E : HeadInterpretation ℂ) (z : ℂ) : (FieldInterpretation.complex.withHeadInterpretation E).exp z = Complex.exp z := rfl

local notation "W" => Heads.complexProductLog

theorem _root_.OSR.Toolkit.HasNonzeroDerivativeNear.productLog {t : ℂ} {z : ℂ → ℂ} (h : HasNonzeroDerivativeNear t z)
    (hD : ∀ᶠ v in 𝓝 t, z v ∈ Heads.productLogPlane) : HasNonzeroDerivativeNear t fun v => W (z v) := by
  obtain ⟨z', h⟩ := h
  refine ⟨fun v => 1 / (Complex.exp (W (z v)) * (1 + W (z v))) * z' v, ?_⟩
  filter_upwards [h, nhdsWithin_le_nhds hD] with v hv hDv
  exact ⟨(Heads.hasDerivAt_complexProductLog hDv).comp v hv.1, mul_ne_zero (one_div_ne_zero
    (mul_ne_zero (Complex.exp_ne_zero _) (Heads.one_add_complexProductLog_ne_zero hDv))) hv.2⟩

/-- `W (a v ^ n)` is constant near no point. -/
theorem Section08_09.hasNonzeroDerivativeNear_productLog_monomial {t a n : ℂ} (ha : a ≠ 0) (hn : n ≠ 0)
    (hp : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane ∨ (v ≠ 0 ∧ ∃ k : ℤ, n = k))
    (hD : ∀ᶠ v in 𝓝 t, a * v ^ n ∈ Heads.productLogPlane) : HasNonzeroDerivativeNear t fun v => W (a * v ^ n) :=
  (((HasNonzeroDerivativeNear.var t).pow hn hp).const_mul ha).productLog hD

/-- `Ei (k W(z))' = e^(k W) z' / (z (1 + W))`. -/
theorem Section08_09.hasDerivAt_ei_productLog {t k z' : ℂ} {z : ℂ → ℂ} (hz : HasDerivAt z z' t)
    (hD : z t ∈ Heads.productLogPlane) (hk : k * W (z t) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => Heads.complexExpIntegralEi (k * W (z v)))
      (Complex.exp (W (z t)) ^ (-1 : ℤ) * Complex.exp (k * W (z t)) * z' /
        (W (z t) * (1 + W (z t)))) t := by
  have h0 := Complex.slitPlane_ne_zero hk
  have hk0 := left_ne_zero_of_mul h0
  have hW := right_ne_zero_of_mul h0
  refine ((Heads.hasDerivAt_complexExpIntegralEi hk).comp t
    (((Heads.hasDerivAt_complexProductLog hD).comp t hz).const_mul k)).congr_deriv ?_
  have h1 := Heads.one_add_complexProductLog_ne_zero hD
  have h2 := Complex.exp_ne_zero (W (z t))
  field_simp

/-- `v ^ m Γ(s + 1, k W) (c W) ^ p / (e^(m W) (k W) ^ s)` with `s = m + p`, `k = -(m + 1)`, and
`W = W(a v)`: the factors of `Γ` are locally constant. -/
theorem Section08_09.hasDerivAt_gamma_productLog {t a c m p : ℂ} (hm : m + 1 ≠ 0) (ha : a ≠ 0)
    (h1 : t ∈ Complex.slitPlane ∨ (t ≠ 0 ∧ ∃ k : ℤ, m = k))
    (hD : a * t ∈ Heads.productLogPlane)
    (hc : c * W (a * t) ∈ Complex.slitPlane ∨ (c * W (a * t) ≠ 0 ∧ ∃ k : ℤ, p = k))
    (hk : -(m + 1) * W (a * t) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => v ^ m * complexIncompleteGamma (m + p + 1) (-(m + 1) * W (a * v)) *
        (c * W (a * v)) ^ p * (a * (m + 1) * Complex.exp (m * W (a * v)) *
          (-(m + 1) * W (a * v)) ^ (m + p))⁻¹)
      (t ^ m * (c * W (a * t)) ^ p * (1 + W (a * t))⁻¹) t := by
  have K := PowerDerivativeLaws.complex
  have h0 := Complex.slitPlane_ne_zero hk
  have hW := right_ne_zero_of_mul h0
  have h2 := Heads.one_add_complexProductLog_ne_zero hD
  have hE := Complex.exp_ne_zero (W (a * t))
  have hzt := Heads.complexProductLog_mul_exp (a * t)
  have ht : t ≠ 0 := h1.elim Complex.slitPlane_ne_zero And.left
  have hw : HasDerivAt (fun v => W (a * v)) (W (a * t) / (t * (1 + W (a * t)))) t := by
    refine ((Heads.hasDerivAt_complexProductLog hD).comp t
      ((hasDerivAt_id' t).const_mul a)).congr_deriv ?_
    field_simp
    linear_combination -hzt
  have d1 : HasDerivAt (fun v : ℂ => v ^ m) (m * t ^ m / t) t := K.hasDerivAt_pow_div h1
  have d2 : HasDerivAt (fun v => (c * W (a * v)) ^ p) _ t := K.hasDerivAt_comp_div hc (hw.const_mul c)
  have d3 : HasDerivAt (fun v => (-(m + 1) * W (a * v)) ^ (m + p)) _ t :=
    K.hasDerivAt_comp_div (.inl hk) (hw.const_mul (-(m + 1)))
  have d4 := (hasDerivAt_complexIncompleteGamma (a := m + p + 1) (.inl hk)).comp t
    (hw.const_mul (-(m + 1)))
  have d5 := (hw.const_mul m).cexp
  have e4 : Complex.exp (-(-(m + 1) * W (a * t))) =
      Complex.exp (m * W (a * t)) * Complex.exp (W (a * t)) := by
    rw [← Complex.exp_add]; ring_nf
  rw [add_sub_cancel_right, e4] at d4
  have hP : (-(m + 1) * W (a * t)) ^ (m + p) ≠ 0 := cpow_ne_zero_of h0 _
  have hF := Complex.exp_ne_zero (m * W (a * t))
  have hc0 : c * W (a * t) ≠ 0 := hc.elim Complex.slitPlane_ne_zero And.left
  have hc1 := left_ne_zero_of_mul hc0
  refine (((d1.fun_mul d4).fun_mul d2).fun_mul (((d5.const_mul (a * (m + 1))).fun_mul
    d3).fun_inv (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hm) hF) hP))).congr_deriv ?_
  simp only [Function.comp, complex_pow]
  generalize complexIncompleteGamma (m + p + 1) _ = G
  generalize (-(m + 1) * W (a * t)) ^ (m + p) = Q at *
  generalize (c * W (a * t)) ^ p = R at *
  generalize t ^ m = T at *
  generalize Complex.exp (m * W (a * t)) = F at *
  generalize Complex.exp (W (a * t)) = X at *
  generalize W (a * t) = w at *
  have ha' : a = w * X / t := by field_simp; linear_combination -hzt
  subst ha'
  field_simp
  ring

/-- `Γ(p + 1, -W) (c W) ^ p / (b (-W) ^ p)` with `W = W(a + b v)`. -/
theorem Section08_09.hasDerivAt_gamma_productLog_linear {t a b c p : ℂ} (hb : b ≠ 0)
    (hD : a + b * t ∈ Heads.productLogPlane)
    (hc : c * W (a + b * t) ∈ Complex.slitPlane ∨ (c * W (a + b * t) ≠ 0 ∧ ∃ k : ℤ, p = k))
    (hk : -W (a + b * t) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => complexIncompleteGamma (p + 1) (-W (a + b * v)) *
        (c * W (a + b * v)) ^ p * (b * (-W (a + b * v)) ^ p)⁻¹)
      ((c * W (a + b * t)) ^ p * (1 + W (a + b * t))⁻¹) t := by
  have K := PowerDerivativeLaws.complex
  have h0 := Complex.slitPlane_ne_zero hk
  have hW := neg_ne_zero.1 h0
  have h2 := Heads.one_add_complexProductLog_ne_zero hD
  have hE := Complex.exp_ne_zero (W (a + b * t))
  have hw : HasDerivAt (fun v => W (a + b * v))
      (b / (Complex.exp (W (a + b * t)) * (1 + W (a + b * t)))) t := by
    refine ((Heads.hasDerivAt_complexProductLog hD).comp t
      (((hasDerivAt_id' t).const_mul b).const_add a)).congr_deriv ?_
    field_simp
  have d2 : HasDerivAt (fun v => (c * W (a + b * v)) ^ p) _ t := K.hasDerivAt_comp_div hc (hw.const_mul c)
  have d3 : HasDerivAt (fun v => (-W (a + b * v)) ^ p) _ t := K.hasDerivAt_comp_div (.inl hk) hw.fun_neg
  have d4 := (hasDerivAt_complexIncompleteGamma (a := p + 1) (.inl hk)).comp t hw.fun_neg
  rw [add_sub_cancel_right, neg_neg] at d4
  have hP : (-W (a + b * t)) ^ p ≠ 0 := cpow_ne_zero_of h0 _
  have hc0 : c * W (a + b * t) ≠ 0 := hc.elim Complex.slitPlane_ne_zero And.left
  have hc1 := left_ne_zero_of_mul hc0
  refine ((d4.fun_mul d2).fun_mul ((d3.const_mul b).fun_inv (mul_ne_zero hb hP))).congr_deriv ?_
  simp only [Function.comp, complex_pow]
  generalize complexIncompleteGamma (p + 1) _ = G
  generalize (-W (a + b * t)) ^ p = Q at *
  generalize (c * W (a + b * t)) ^ p = R at *
  generalize Complex.exp (W (a + b * t)) = X at *
  generalize W (a + b * t) = w at *
  field_simp
  ring

/-- `a ^ p Ei(-p W(a v ^ n))` for an integer `p` with `m + n p = -1`. -/
theorem Section08_09.hasDerivAt_ei_productLog_monomial {t a n m d : ℂ} {p : ℤ} (hm : m + n * p = -1)
    (hd : d ≠ 0) (hn : n ≠ 0) (h1 : t ∈ Complex.slitPlane ∨ (t ≠ 0 ∧ ∃ k : ℤ, n = k))
    (hD : a * t ^ n ∈ Heads.productLogPlane) (hk : -(p : ℂ) * W (a * t ^ n) ∈ Complex.slitPlane) :
    HasDerivAt (fun v => a ^ p * Heads.complexExpIntegralEi (-(p : ℂ) * W (a * v ^ n)) * (d * n)⁻¹)
      (t ^ m * W (a * t ^ n) ^ p * (d * (1 + W (a * t ^ n)))⁻¹) t := by
  have ht : t ≠ 0 := h1.elim Complex.slitPlane_ne_zero And.left
  have hW := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hk)
  have h2 := Heads.one_add_complexProductLog_ne_zero hD
  have hzt := Heads.complexProductLog_mul_exp (a * t ^ n)
  have hT : t ^ n ≠ 0 := cpow_ne_zero_of ht _
  have d1 : HasDerivAt (fun v : ℂ => a * v ^ n) (a * (n * t ^ n / t)) t :=
    (PowerDerivativeLaws.complex.hasDerivAt_pow_div h1).const_mul a
  refine (((hasDerivAt_ei_productLog d1 hD hk).const_mul (a ^ p)).mul_const (d * n)⁻¹).congr_deriv ?_
  have e1 : t ^ m = t⁻¹ * ((t ^ n) ^ p)⁻¹ := by
    rw [show m = -1 - n * p by linear_combination hm, Complex.cpow_sub _ _ ht, Complex.cpow_neg_one,
      Complex.cpow_mul_int, div_eq_mul_inv]
  have e2 : Complex.exp (-(p : ℂ) * W (a * t ^ n)) = (Complex.exp (W (a * t ^ n)) ^ p)⁻¹ := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_int_mul]
  have hX := Complex.exp_ne_zero (W (a * t ^ n))
  have e3 : a ^ p * (t ^ n) ^ p = W (a * t ^ n) ^ p * Complex.exp (W (a * t ^ n)) ^ p := by
    rw [← mul_zpow, ← mul_zpow, hzt]
  rw [e1, e2, zpow_neg_one]
  have h3 := zpow_ne_zero p hX
  have h4 := zpow_ne_zero p hT
  have h5 : a * t ^ n = W (a * t ^ n) * Complex.exp (W (a * t ^ n)) := hzt.symm
  generalize W (a * t ^ n) = w at *
  generalize Complex.exp w = X at *
  generalize t ^ n = T at *
  generalize X ^ p = Xp at *
  generalize w ^ p = wp at *
  generalize T ^ p = Tp at *
  generalize a ^ p = ap at *
  field_simp
  linear_combination a * T * e3 + wp * Xp * h5

/-- What a rule over ℂ off its cuts has to show, in terms of `ℂ`. -/
theorem Section08_09.holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative {hs : List HeadSemantics} {r : CalculusRule} {e : Expr}
    (hr : r = { r with shape := .antideriv, x := "x", excluded := [], offCutComplex := [e] })
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) r.body) →
      ((∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) e) ∧ HasNonzeroDerivativeNear t fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) (Function.update env "x" v) e) ∧
      ((∀ᶠ v in 𝓝 t, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) e ∈ Complex.slitPlane) →
        (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) r.result) ∧
        HasDerivAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
            (Function.update env "x" v) r.result)
          (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
            (Function.update env "x" t) r.body) t)) : r.HoldsOffAllCutsWithHeads hs .complex := by
  rw [hr]
  refine ⟨hsup, fun E hE => ⟨branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e' he => ?_,
    antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane fun env hcs t hF => ?_⟩⟩
  · obtain rfl := List.mem_singleton.1 he
    exact (h E hE env hcs t hF).1
  · exact (h E hE env hcs t (hF.mono fun v hv => hv.1)).2
      (hF.mono fun v hv => (hv.2 e (List.mem_singleton.2 rfl)).2)

/-- RUBI 8.9 #14, over ℂ off the cut of `Ei`. -/
theorem rubi08_09Rule014OneOverProductOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule014OneOverProductOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads rubi08_09Rule014OneOverProductOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine Section08_09.holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative rfl
    (by simp [AllHeadsHaveMeaning, rubi08_09Rule014OneOverProductOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads, Heads.productLog, Heads.expIntegralEi]) fun E hE env hcs t hF => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule014OneOverProductOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]))
  have ei := Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule014OneOverProductOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm.heads]))
  simp [rubi08_09Rule014OneOverProductOfProductLogOfLinearAndLinearInProductLogOfLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, ei.head,
    ei.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨hb, hd⟩ := hcs
  obtain ⟨hD, -⟩ := hF
  refine ⟨⟨hD, (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add a).productLog hD⟩, fun hS => ⟨⟨⟨hD, hS⟩,
    .inl ⟨hb, hd⟩⟩, ?_⟩⟩
  have hDt := hD.self_of_nhds
  have hw := Complex.slitPlane_ne_zero hS.self_of_nhds
  have hw1 := Heads.one_add_complexProductLog_ne_zero hDt
  have hX := Complex.exp_ne_zero (W (a + b * t))
  have H := Section08_09.hasDerivAt_ei_productLog (k := 1) (((hasDerivAt_id' t).const_mul b).const_add a) hDt
    (by simpa using hS.self_of_nhds)
  simp only [one_mul] at H
  refine (H.mul_const (d⁻¹ * b⁻¹)).congr_deriv ?_
  rw [show d + d * W (a + b * t) = d * (1 + W (a + b * t)) by ring]
  field_simp

/-- RUBI 8.9 #18, over ℂ off the cut of `Γ(p + 1, z)` and `z ^ p`. -/
theorem rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm.heads rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine Section08_09.holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative rfl
    (by simp [AllHeadsHaveMeaning, rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm.heads, Heads.productLog, Heads.incompleteGamma]) fun E hE env hcs t hF => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm.heads]))
  have gc := Section08_06.IncompleteGammaDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm.heads]))
  simp [rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, gc.head,
    gc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, a + b * x ∈ Heads.productLogPlane := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c * W (a + b * x)) p := ‹_›
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hV := (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add a).productLog hD
  refine ⟨⟨hD, (hV.const_mul (neg_ne_zero.2 one_ne_zero)).congr fun v => by simp⟩, fun hS => ?_⟩
  have h2 : ∀ᶠ x in 𝓝 t, -W (a + b * x) ∈ incompleteGammaDomain (p + 1) := hS.mono fun x h => .inl h
  have h3 : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (-W (a + b * x)) p :=
    hS.mono fun x h => .inl h
  have h4 : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).pow (-W (a + b * x)) p ≠ 0 := hS.mono fun x h => by
    simpa [PowerExtension.complexWithHeads, Complex.cpow_eq_zero_iff] using
      fun h0 => absurd h0 (neg_ne_zero.1 (Complex.slitPlane_ne_zero h))
  have h6 : ∀ᶠ x in 𝓝 t, (¬b = 0 ∧ ¬d = 0) ∧ ¬(PowerExtension.complexWithHeads E).pow (-W (a + b * x)) p = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined (b * d * (PowerExtension.complexWithHeads E).pow (-W (a + b * x)) p) (-1) :=
    h4.mono fun x h => .inl ⟨⟨hb, hd⟩, h⟩
  refine ⟨by from_hyps, ?_⟩
  refine ((Section08_09.hasDerivAt_gamma_productLog_linear hb hD.self_of_nhds hp.self_of_nhds
    hS.self_of_nhds).mul_const d⁻¹).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show d + d * W (a + b * t) = d * (1 + W (a + b * t)) by ring, mul_inv]
    simp only [PowerExtension.complexWithHeads]
    ring
  · simp only [PowerExtension.complexWithHeads, mul_inv]
    ring

/-- RUBI 8.9 #42, over ℂ off the cut of `Γ(m + p + 1, z)` and `z ^ (m + p)`. -/
theorem rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm.heads rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine Section08_09.holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative rfl
    (by simp [AllHeadsHaveMeaning, rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm.heads, Heads.productLog, Heads.incompleteGamma]) fun E hE env hcs t hF => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm.heads]))
  have gc := Section08_06.IncompleteGammaDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm.heads]))
  simp [rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "m" = m at *
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, a * x ∈ Heads.productLogPlane := ‹_›
  have hm : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined x m := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm1 : m + 1 ≠ 0 := fun h => ‹¬m = -1› (by linear_combination h)
  have hp : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c * W (a * x)) p := ‹_›
  have e0 : -1 + -m = -(m + 1) := by ring
  rw [e0]
  refine ⟨⟨hD, (((HasNonzeroDerivativeNear.var t).const_mul ha).productLog hD).const_mul (neg_ne_zero.2 hm1)⟩, fun hS => ?_⟩
  have h2 : ∀ᶠ x in 𝓝 t, -(m + 1) * W (a * x) ∈ incompleteGammaDomain (m + p + 1) := hS.mono fun x h => .inl h
  have h3 : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (-(m + 1) * W (a * x)) (m + p) :=
    hS.mono fun x h => .inl h
  have h6 : ∀ᶠ x in 𝓝 t, (((¬a = 0 ∧ ¬d = 0) ∧ ¬m + 1 = 0) ∧
      ¬(FieldInterpretation.complex.withHeadInterpretation E).exp (m * W (a * x)) = 0) ∧
      ¬(PowerExtension.complexWithHeads E).pow (-(m + 1) * W (a * x)) (m + p) = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined (a * d * (m + 1) * (FieldInterpretation.complex.withHeadInterpretation E).exp (m * W (a * x)) *
        (PowerExtension.complexWithHeads E).pow (-(m + 1) * W (a * x)) (m + p)) (-1) :=
    hS.mono fun x h => .inl ⟨⟨⟨⟨ha, hd⟩, hm1⟩, Complex.exp_ne_zero _⟩,
      Section08_09.cpow_ne_zero_of (Complex.slitPlane_ne_zero h) _⟩
  refine ⟨by from_hyps, ?_⟩
  refine ((Section08_09.hasDerivAt_gamma_productLog hm1 ha hm.self_of_nhds hD.self_of_nhds hp.self_of_nhds
    hS.self_of_nhds).mul_const d⁻¹).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show d + d * W (a * t) = d * (1 + W (a * t)) by ring, mul_inv]
    simp only [PowerExtension.complexWithHeads]
    ring
  · simp only [PowerExtension.complexWithHeads, Section08_09.withHeadInterpretation_exp, mul_inv]
    ring

/-- RUBI 8.9 #32, over ℂ off the cut of `Γ(m + 1, z)` and `z ^ m`. -/
theorem rubi08_09Rule032XPowerOverLinearInProductLogClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule032XPowerOverLinearInProductLogClosedForm.heads rubi08_09Rule032XPowerOverLinearInProductLogClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine Section08_09.holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative rfl
    (by simp [AllHeadsHaveMeaning, rubi08_09Rule032XPowerOverLinearInProductLogClosedForm.heads, Heads.productLog, Heads.incompleteGamma]) fun E hE env hcs t hF => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule032XPowerOverLinearInProductLogClosedForm.heads]))
  have gc := Section08_06.IncompleteGammaDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule032XPowerOverLinearInProductLogClosedForm.heads]))
  simp [rubi08_09Rule032XPowerOverLinearInProductLogClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "d" = d, env "m" = m at *
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, a * x ∈ Heads.productLogPlane := ‹_›
  have hm : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined x m := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hd : d ≠ 0 := ‹_›
  have hm1 : m + 1 ≠ 0 := fun h => ‹∀ x : ℤ, ¬(FieldInterpretation.complex.withHeadInterpretation E).toInt? m = some x› (-1)
    (((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).2 (by
    push_cast
    linear_combination h))
  have e0 : -1 + -m = -(m + 1) := by ring
  rw [e0]
  refine ⟨⟨hD, (((HasNonzeroDerivativeNear.var t).const_mul ha).productLog hD).const_mul (neg_ne_zero.2 hm1)⟩, fun hS => ?_⟩
  have h2 : ∀ᶠ x in 𝓝 t, -(m + 1) * W (a * x) ∈ incompleteGammaDomain (m + 1) := hS.mono fun x h => .inl h
  have h3 : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (-(m + 1) * W (a * x)) (m) :=
    hS.mono fun x h => .inl h
  have h6 : ∀ᶠ x in 𝓝 t, (((¬a = 0 ∧ ¬d = 0) ∧ ¬m + 1 = 0) ∧
      ¬(FieldInterpretation.complex.withHeadInterpretation E).exp (m * W (a * x)) = 0) ∧
      ¬(PowerExtension.complexWithHeads E).pow (-(m + 1) * W (a * x)) m = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined (a * d * (m + 1) * (FieldInterpretation.complex.withHeadInterpretation E).exp (m * W (a * x)) *
        (PowerExtension.complexWithHeads E).pow (-(m + 1) * W (a * x)) m) (-1) :=
    hS.mono fun x h => .inl ⟨⟨⟨⟨ha, hd⟩, hm1⟩, Complex.exp_ne_zero _⟩,
      Section08_09.cpow_ne_zero_of (Complex.slitPlane_ne_zero h) _⟩
  refine ⟨by from_hyps, ?_⟩
  refine ((Section08_09.hasDerivAt_gamma_productLog (c := 1) (p := 0) hm1 ha hm.self_of_nhds hD.self_of_nhds
    (.inr ⟨by simpa using right_ne_zero_of_mul (Complex.slitPlane_ne_zero hS.self_of_nhds), 0, by simp⟩)
    hS.self_of_nhds).mul_const d⁻¹).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show d + d * W (a * t) = d * (1 + W (a * t)) by ring, mul_inv]
    simp only [PowerExtension.complexWithHeads, Complex.cpow_zero]
    ring
  · simp only [PowerExtension.complexWithHeads, Section08_09.withHeadInterpretation_exp, mul_inv, add_zero, Complex.cpow_zero]
    ring

/-- RUBI 8.9 #33, over ℂ off the cut of `ln` in the result. -/
theorem rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm.heads rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine Section08_09.holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative rfl
    (by simp [AllHeadsHaveMeaning, rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm.heads, Heads.productLog]) fun E hE env hcs t hF => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm.heads]))
  simp [rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "n" = n, env "d" = d at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * (PowerExtension.complexWithHeads E).pow x n ∈ Heads.productLogPlane := ‹_›
  refine ⟨⟨⟨hn, hD⟩, Section08_09.hasNonzeroDerivativeNear_productLog_monomial ha hn0 hn hD⟩, fun hS => ⟨⟨⟨⟨hn, hD⟩,
    hS.mono fun x h => Complex.slitPlane_ne_zero h⟩, .inl ⟨hd, hn0⟩⟩, ?_⟩⟩
  have hw := Complex.slitPlane_ne_zero hS.self_of_nhds
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hw
  have h1 := wc.one_add_ne _ hD.self_of_nhds
  refine (((Complex.hasDerivAt_log hS.self_of_nhds).comp t ((wc.deriv _ hD.self_of_nhds hw).comp t
    ((K.hasDerivAt_pow_div hn.self_of_nhds).const_mul a))).mul_const (n⁻¹ * d⁻¹)).congr_deriv ?_
  have hT := right_ne_zero_of_mul hz
  rw [show d + d * W (a * (PowerExtension.complexWithHeads E).pow t n) =
    d * (1 + W (a * (PowerExtension.complexWithHeads E).pow t n)) by ring]
  field_simp

/-- RUBI 8.9 #23, over ℂ off the cut of `Ei`. -/
theorem rubi08_09Rule023PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule023PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads rubi08_09Rule023PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine Section08_09.holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative rfl
    (by simp [AllHeadsHaveMeaning, rubi08_09Rule023PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.productLog, Heads.expIntegralEi]) fun E hE env hcs t hF => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule023PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]))
  have ei := Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule023PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]))
  simp [rubi08_09Rule023PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, ei.head, ei.dom,
    (FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "n" = n, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, p = k›
  have hD : ∀ᶠ x in 𝓝 t, a * (PowerExtension.complexWithHeads E).pow x n ∈ Heads.productLogPlane := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined x n := ‹_›
  have hd : d ≠ 0 := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  have hk0 : (k : ℂ) ≠ 0 := ‹_›
  have hA : (PowerExtension.complexWithHeads E).powDefined a k := .inr ⟨ha, k, rfl⟩
  refine ⟨⟨⟨hn, hD⟩, ((Section08_09.hasNonzeroDerivativeNear_productLog_monomial ha hn0 hn hD).const_mul (neg_ne_zero.2 hk0)).congr
    fun v => by simp only [neg_mul]; rfl⟩, fun hS => ⟨⟨⟨hA, ⟨hn, hD⟩, hS⟩, .inl ⟨hd, hn0⟩⟩, ?_⟩⟩
  refine (Section08_09.hasDerivAt_ei_productLog_monomial (m := 0) (by rw [zero_add]; exact ‹n * (k : ℂ) = -1›) hd hn0
    hn.self_of_nhds hD.self_of_nhds (by rw [neg_mul]; exact hS.self_of_nhds)).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  · simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_add, mul_one, Complex.cpow_zero, one_mul]
  · simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_inv, neg_mul]
    ring

/-- RUBI 8.9 #37, over ℂ off the cut of `Ei`. -/
theorem rubi08_09Rule037XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule037XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads rubi08_09Rule037XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine Section08_09.holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative rfl
    (by simp [AllHeadsHaveMeaning, rubi08_09Rule037XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads, Heads.productLog, Heads.expIntegralEi]) fun E hE env hcs t hF => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule037XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]))
  have ei := Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule037XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm.heads]))
  simp [rubi08_09Rule037XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, ei.head, ei.dom,
    (FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "n" = n, env "p" = p, env "d" = d, env "m" = m at *
  casesm* _ ∧ _
  obtain ⟨k, rfl⟩ := ‹∃ k : ℤ, p = k›
  have hD : ∀ᶠ x in 𝓝 t, a * (PowerExtension.complexWithHeads E).pow x n ∈ Heads.productLogPlane := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined x n := ‹_›
  have hd : d ≠ 0 := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  have hk0 : (k : ℂ) ≠ 0 := ‹_›
  have hA : (PowerExtension.complexWithHeads E).powDefined a k := .inr ⟨ha, k, rfl⟩
  refine ⟨⟨⟨hn, hD⟩, ((Section08_09.hasNonzeroDerivativeNear_productLog_monomial ha hn0 hn hD).const_mul (neg_ne_zero.2 hk0)).congr
    fun v => by simp only [neg_mul]; rfl⟩, fun hS => ⟨⟨⟨hA, ⟨hn, hD⟩, hS⟩, .inl ⟨hd, hn0⟩⟩, ?_⟩⟩
  refine (Section08_09.hasDerivAt_ei_productLog_monomial ‹m + n * (k : ℂ) = -1› hd hn0 hn.self_of_nhds hD.self_of_nhds
    (by rw [neg_mul]; exact hS.self_of_nhds)).congr_deriv ?_ |>.congr_of_eventuallyEq
      (.of_forall fun v => ?_)
  · simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_add, mul_one]
  · simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_inv, neg_mul]
    ring

end

end OSR.Rubi
