module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_09.StatedRules014To042
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_06.Lemmas
import OSR.Rubi.Chapter08.Section08_09.Lemmas
import OSR.Rubi.Chapter08.Section08_09.ProofsRules014To042InClosedFormPart2
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Product logarithm primitives on the complex incomplete gamma slit plane -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "W" => Heads.complexProductLog

private theorem exp_with_heads (E : HeadInterpretation ℂ) (z : ℂ) :
    (FieldInterpretation.complex.withHeadInterpretation E).exp z = Complex.exp z := rfl

/-- Keep the written divisors; the integrand supplies its own power and ProductLog domains. -/
def rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithWrittenDivisors : CalculusRule := { rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm with
  id := "integration.rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithWrittenDivisors"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:18"
  conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithWrittenDivisors.heads : List HeadSemantics := [Heads.productLog, Heads.incompleteGamma]

theorem rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithWrittenDivisors.heads rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <| by
  refine Section08_09.holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative rfl
    (by simp [AllHeadsHaveMeaning, rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithWrittenDivisors.heads, Heads.productLog, Heads.incompleteGamma]) fun E hE env hcs t hF => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithWrittenDivisors.heads]))
  have gc := Section08_06.IncompleteGammaDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithWrittenDivisors.heads]))
  simp [rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormWithWrittenDivisors, rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, gc.head,
    gc.dom, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d at *
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, a + b * x ∈ Heads.productLogPlane := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c * W (a + b * x)) p := ‹_›
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := by
    have hDen : ∀ᶠ x in 𝓝 t, d + d * W (a + b * x) ≠ 0 ∨
        (PowerExtension.complexWithHeads E).powDefined (d + d * W (a + b * x)) (-1) := ‹_›
    intro h
    exact (hDen.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [h])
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

/-- Keep the written divisors; the integrand supplies its own power and ProductLog domains. -/
def rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithWrittenDivisors : CalculusRule := { rubi08_09Rule032XPowerOverLinearInProductLogClosedForm with
  id := "integration.rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithWrittenDivisors"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:32"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "m") (.int (-1))] }

noncomputable def rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithWrittenDivisors.heads : List HeadSemantics := [Heads.productLog, Heads.incompleteGamma]

theorem rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithWrittenDivisors.heads rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <| by
  refine Section08_09.holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative rfl
    (by simp [AllHeadsHaveMeaning, rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithWrittenDivisors.heads, Heads.productLog, Heads.incompleteGamma]) fun E hE env hcs t hF => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithWrittenDivisors.heads]))
  have gc := Section08_06.IncompleteGammaDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithWrittenDivisors.heads]))
  simp [rubi08_09Rule032XPowerOverLinearInProductLogClosedFormWithWrittenDivisors, rubi08_09Rule032XPowerOverLinearInProductLogClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "d" = d, env "m" = m at *
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, a * x ∈ Heads.productLogPlane := ‹_›
  have hm : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined x m := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hd : d ≠ 0 := by
    have hDen : ∀ᶠ x in 𝓝 t, d + d * W (a * x) ≠ 0 ∨
        (PowerExtension.complexWithHeads E).powDefined (d + d * W (a * x)) (-1) := ‹_›
    intro h
    exact (hDen.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [h])
  have hm1 : m + 1 ≠ 0 := fun h => ‹¬m = -1› (by linear_combination h)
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
  · simp only [PowerExtension.complexWithHeads, exp_with_heads, mul_inv, add_zero, Complex.cpow_zero]
    ring

/-- Keep the written divisors; the integrand supplies its own power and ProductLog domains. -/
def rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithWrittenDivisors : CalculusRule := { rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm with
  id := "integration.rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithWrittenDivisors"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:42"
  conditions := [.ne (.var "m") (.int (-1))] }

noncomputable def rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithWrittenDivisors.heads : List HeadSemantics := [Heads.productLog, Heads.incompleteGamma]

theorem rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithWrittenDivisors.heads rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <| by
  refine Section08_09.holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative rfl
    (by simp [AllHeadsHaveMeaning, rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithWrittenDivisors.heads, Heads.productLog, Heads.incompleteGamma]) fun E hE env hcs t hF => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithWrittenDivisors.heads]))
  have gc := Section08_06.IncompleteGammaDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithWrittenDivisors.heads]))
  simp [rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormWithWrittenDivisors, rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "m" = m at *
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, a * x ∈ Heads.productLogPlane := ‹_›
  have hm : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined x m := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c * W (a * x)) p := ‹_›
  have ha := left_ne_zero_of_mul (wc.arg_ne _ hD.self_of_nhds
    (right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)))
  have hd : d ≠ 0 := by
    have hDen : ∀ᶠ x in 𝓝 t, d + d * W (a * x) ≠ 0 ∨
        (PowerExtension.complexWithHeads E).powDefined (d + d * W (a * x)) (-1) := ‹_›
    intro h
    exact (hDen.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [h])
  have hm1 : m + 1 ≠ 0 := fun h => ‹¬m = -1› (by linear_combination h)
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
  · simp only [PowerExtension.complexWithHeads, exp_with_heads, mul_inv]
    ring


private theorem hasDerivAt_entire_gamma_productLog {t a c m p : ℂ} (hm : m + 1 ≠ 0) (ha : a ≠ 0)
    (h1 : t ∈ Complex.slitPlane ∨ (t ≠ 0 ∧ ∃ k : ℤ, m = k))
    (hD : a * t ∈ Heads.productLogPlane)
    (hc : c * W (a * t) ∈ Complex.slitPlane ∨ (c * W (a * t) ≠ 0 ∧ ∃ k : ℤ, p = k))
    (hk : -(m + 1) * W (a * t) ∈ incompleteGammaDomain (m + p + 1))
    (hpow : PowerExtension.complex.powDefined (-(m + 1) * W (a * t)) (m + p)) :
    HasDerivAt (fun v => v ^ m * complexIncompleteGamma (m + p + 1) (-(m + 1) * W (a * v)) *
        (c * W (a * v)) ^ p * (a * (m + 1) * Complex.exp (m * W (a * v)) *
          (-(m + 1) * W (a * v)) ^ (m + p))⁻¹)
      (t ^ m * (c * W (a * t)) ^ p * (1 + W (a * t))⁻¹) t := by
  have K := PowerDerivativeLaws.complex
  have h0 := K.ne_zero _ _ hpow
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
    K.hasDerivAt_comp_div hpow (hw.const_mul (-(m + 1)))
  have d4 := (hasDerivAt_complexIncompleteGamma (a := m + p + 1) hk).comp t
    (hw.const_mul (-(m + 1)))
  have d5 := (hw.const_mul m).cexp
  have e4 : Complex.exp (-(-(m + 1) * W (a * t))) =
      Complex.exp (m * W (a * t)) * Complex.exp (W (a * t)) := by
    rw [← Complex.exp_add]; ring_nf
  rw [add_sub_cancel_right, e4] at d4
  have hP : (-(m + 1) * W (a * t)) ^ (m + p) ≠ 0 := Section08_09.cpow_ne_zero_of h0 _
  have hF := Complex.exp_ne_zero (m * W (a * t))
  have hc0 : c * W (a * t) ≠ 0 := hc.elim Complex.slitPlane_ne_zero And.left
  have hc1 := left_ne_zero_of_mul hc0
  refine (((d1.fun_mul d4).fun_mul d2).fun_mul (((d5.const_mul (a * (m + 1))).fun_mul
    d3).fun_inv (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hm) hF) hP))).congr_deriv ?_
  simp only [Function.comp, PowerExtension.complex]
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

private theorem hasDerivAt_entire_gamma_productLog_linear {t a b c p : ℂ} (hb : b ≠ 0)
    (hD : a + b * t ∈ Heads.productLogPlane)
    (hc : c * W (a + b * t) ∈ Complex.slitPlane ∨ (c * W (a + b * t) ≠ 0 ∧ ∃ k : ℤ, p = k))
    (hk : -W (a + b * t) ∈ incompleteGammaDomain (p + 1))
    (hpow : PowerExtension.complex.powDefined (-W (a + b * t)) p) :
    HasDerivAt (fun v => complexIncompleteGamma (p + 1) (-W (a + b * v)) *
        (c * W (a + b * v)) ^ p * (b * (-W (a + b * v)) ^ p)⁻¹)
      ((c * W (a + b * t)) ^ p * (1 + W (a + b * t))⁻¹) t := by
  have K := PowerDerivativeLaws.complex
  have h0 := K.ne_zero _ _ hpow
  have hW := neg_ne_zero.1 h0
  have h2 := Heads.one_add_complexProductLog_ne_zero hD
  have hE := Complex.exp_ne_zero (W (a + b * t))
  have hw : HasDerivAt (fun v => W (a + b * v))
      (b / (Complex.exp (W (a + b * t)) * (1 + W (a + b * t)))) t := by
    refine ((Heads.hasDerivAt_complexProductLog hD).comp t
      (((hasDerivAt_id' t).const_mul b).const_add a)).congr_deriv ?_
    field_simp
  have d2 : HasDerivAt (fun v => (c * W (a + b * v)) ^ p) _ t := K.hasDerivAt_comp_div hc (hw.const_mul c)
  have d3 : HasDerivAt (fun v => (-W (a + b * v)) ^ p) _ t := K.hasDerivAt_comp_div hpow hw.fun_neg
  have d4 := (hasDerivAt_complexIncompleteGamma (a := p + 1) hk).comp t hw.fun_neg
  rw [add_sub_cancel_right, neg_neg] at d4
  have hP : (-W (a + b * t)) ^ p ≠ 0 := Section08_09.cpow_ne_zero_of h0 _
  have hc0 : c * W (a + b * t) ≠ 0 := hc.elim Complex.slitPlane_ne_zero And.left
  have hc1 := left_ne_zero_of_mul hc0
  refine ((d4.fun_mul d2).fun_mul ((d3.const_mul b).fun_inv (mul_ne_zero hb hP))).congr_deriv ?_
  simp only [Function.comp, PowerExtension.complex]
  generalize complexIncompleteGamma (p + 1) _ = G
  generalize (-W (a + b * t)) ^ p = Q at *
  generalize (c * W (a + b * t)) ^ p = R at *
  generalize Complex.exp (W (a + b * t)) = X at *
  generalize W (a + b * t) = w at *
  field_simp
  ring

private theorem gamma_at_integer_order {s z : ℂ} (hz : z ≠ 0) (h : ∃ k : ℤ, s = k)
    (hn : 0 ≤ s.re) : z ∈ incompleteGammaDomain (s + 1) ∧ PowerExtension.complex.powDefined z s := by
  obtain ⟨k, rfl⟩ := h
  have hk : 0 ≤ k := by exact_mod_cast hn
  refine ⟨.inr ⟨k.toNat, ?_⟩, .inr ⟨hz, k, rfl⟩⟩
  exact congrArg (fun n : ℤ => (n : ℂ) + 1) (Int.toNat_of_nonneg hk).symm

/-- Nonnegative integral order makes both the gamma and power factors regular across the cut. -/
def rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormAtIntegralGammaOrder : CalculusRule := { rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm with
  id := "integration.rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormAtIntegralGammaOrder"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:18"
  conditions := [.int (.var "p"), .ge (.var "p") (.int 0), .ne (.var "b") (.int 0)]
  offCutComplex := [] }

noncomputable def rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormAtIntegralGammaOrder.heads : List HeadSemantics := [Heads.productLog, Heads.incompleteGamma]

theorem rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormAtIntegralGammaOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormAtIntegralGammaOrder.heads rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormAtIntegralGammaOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormAtIntegralGammaOrder.heads, Heads.productLog, Heads.incompleteGamma], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormAtIntegralGammaOrder.heads]))
  have gc := Section08_06.IncompleteGammaDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormAtIntegralGammaOrder.heads]))
  simp [rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedFormAtIntegralGammaOrder, rubi08_09Rule018PowerOfProductLogOfLinearOverLinearInProductLogOfLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, gc.head,
    gc.dom, K.pow_neg_one] at hcs hF ⊢
  simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] at hcs
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d at *
  have hInt : ∃ k : ℤ, p = k := hcs.1
  have hRe : 0 ≤ (p).re := by
    rcases hcs.2.1 with ⟨_, h⟩ | h
    · exact h.le
    · have h' := congrArg Complex.re h
      simpa using le_of_eq h'.symm
  have hRest := hcs.2.2
  clear hcs
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, a + b * x ∈ Heads.productLogPlane := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c * W (a + b * x)) p := ‹_›
  have hb : b ≠ 0 := ‹_›
  have hd : d ≠ 0 := by
    have hDen : ∀ᶠ x in 𝓝 t, d + d * W (a + b * x) ≠ 0 ∨
        (PowerExtension.complexWithHeads E).powDefined (d + d * W (a + b * x)) (-1) := ‹_›
    intro h
    exact (hDen.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [h])
  have hz : ∀ᶠ x in 𝓝 t, -W (a + b * x) ≠ 0 := hp.mono fun _ hpv =>
    neg_ne_zero.2 (right_ne_zero_of_mul (K.ne_zero _ _ hpv))
  have h2 := hz.mono fun _ hv => (gamma_at_integer_order hv hInt hRe).1
  have h3 := hz.mono fun _ hv => (gamma_at_integer_order hv hInt hRe).2
  have h4 : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).pow (-W (a + b * x)) p ≠ 0 :=
    hz.mono fun _ hv => Section08_09.cpow_ne_zero_of hv _
  have h6 : ∀ᶠ x in 𝓝 t, (¬b = 0 ∧ ¬d = 0) ∧ ¬(PowerExtension.complexWithHeads E).pow (-W (a + b * x)) p = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined (b * d * (PowerExtension.complexWithHeads E).pow (-W (a + b * x)) p) (-1) :=
    h4.mono fun x h => .inl ⟨⟨hb, hd⟩, h⟩
  refine ⟨by from_hyps, ?_⟩
  refine ((hasDerivAt_entire_gamma_productLog_linear hb hD.self_of_nhds hp.self_of_nhds
    h2.self_of_nhds h3.self_of_nhds).mul_const d⁻¹).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show d + d * W (a + b * t) = d * (1 + W (a + b * t)) by ring, mul_inv]
    simp only [PowerExtension.complexWithHeads]
    ring
  · simp only [PowerExtension.complexWithHeads, mul_inv]
    ring

/-- Nonnegative integral order makes both the gamma and power factors regular across the cut. -/
def rubi08_09Rule032XPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder : CalculusRule := { rubi08_09Rule032XPowerOverLinearInProductLogClosedForm with
  id := "integration.rubi08_09Rule032XPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:32"
  conditions := [.int (.var "m"), .ge (.var "m") (.int 0), .ne (.var "a") (.int 0), .ne (.var "m") (.int (-1))]
  offCutComplex := [] }

noncomputable def rubi08_09Rule032XPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder.heads : List HeadSemantics := [Heads.productLog, Heads.incompleteGamma]

theorem rubi08_09Rule032XPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule032XPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder.heads rubi08_09Rule032XPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule032XPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder.heads, Heads.productLog, Heads.incompleteGamma], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule032XPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder.heads]))
  have gc := Section08_06.IncompleteGammaDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule032XPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder.heads]))
  simp [rubi08_09Rule032XPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder, rubi08_09Rule032XPowerOverLinearInProductLogClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] at hcs
  generalize env "a" = a, env "d" = d, env "m" = m at *
  have hInt : ∃ k : ℤ, m = k := hcs.1
  have hRe : 0 ≤ (m).re := by
    rcases hcs.2.1 with ⟨_, h⟩ | h
    · exact h.le
    · have h' := congrArg Complex.re h
      simpa using le_of_eq h'.symm
  have hRest := hcs.2.2
  clear hcs
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, a * x ∈ Heads.productLogPlane := ‹_›
  have hm : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined x m := ‹_›
  have ha : a ≠ 0 := ‹_›
  have hd : d ≠ 0 := by
    have hDen : ∀ᶠ x in 𝓝 t, d + d * W (a * x) ≠ 0 ∨
        (PowerExtension.complexWithHeads E).powDefined (d + d * W (a * x)) (-1) := ‹_›
    intro h
    exact (hDen.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [h])
  have hm1 : m + 1 ≠ 0 := fun h => ‹¬m = -1› (by linear_combination h)
  have e0 : -1 + -m = -(m + 1) := by ring
  rw [e0]
  have hz : ∀ᶠ x in 𝓝 t, -(m + 1) * W (a * x) ≠ 0 := (hm.and hD).mono fun x ⟨hv, hDv⟩ =>
    mul_ne_zero (neg_ne_zero.2 hm1) (wc.ne_zero _ hDv (mul_ne_zero ha (K.ne_zero _ _ hv)))
  have h2 := hz.mono fun _ hv => (gamma_at_integer_order hv hInt hRe).1
  have h3 := hz.mono fun _ hv => (gamma_at_integer_order hv hInt hRe).2
  have h6 : ∀ᶠ x in 𝓝 t, (((¬a = 0 ∧ ¬d = 0) ∧ ¬m + 1 = 0) ∧
      ¬(FieldInterpretation.complex.withHeadInterpretation E).exp (m * W (a * x)) = 0) ∧
      ¬(PowerExtension.complexWithHeads E).pow (-(m + 1) * W (a * x)) m = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined (a * d * (m + 1) * (FieldInterpretation.complex.withHeadInterpretation E).exp (m * W (a * x)) *
        (PowerExtension.complexWithHeads E).pow (-(m + 1) * W (a * x)) m) (-1) :=
    hz.mono fun x h => .inl ⟨⟨⟨⟨ha, hd⟩, hm1⟩, Complex.exp_ne_zero _⟩,
      Section08_09.cpow_ne_zero_of h _⟩
  refine ⟨by from_hyps, ?_⟩
  refine ((hasDerivAt_entire_gamma_productLog (c := 1) (p := 0) hm1 ha hm.self_of_nhds hD.self_of_nhds
    (.inr ⟨by simpa using right_ne_zero_of_mul hz.self_of_nhds, 0, by simp⟩)
    (by simpa using h2.self_of_nhds) (by simpa using h3.self_of_nhds)).mul_const d⁻¹).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show d + d * W (a * t) = d * (1 + W (a * t)) by ring, mul_inv]
    simp only [PowerExtension.complexWithHeads, Complex.cpow_zero]
    ring
  · simp only [PowerExtension.complexWithHeads, exp_with_heads, mul_inv, add_zero, Complex.cpow_zero]
    ring

/-- Nonnegative integral order makes both the gamma and power factors regular across the cut. -/
def rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder : CalculusRule := { rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm with
  id := "integration.rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:42"
  conditions := [.int (.app2 .add (.var "m") (.var "p")), .ge (.app2 .add (.var "m") (.var "p")) (.int 0), .ne (.var "m") (.int (-1))]
  offCutComplex := [] }

noncomputable def rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder.heads : List HeadSemantics := [Heads.productLog, Heads.incompleteGamma]

theorem rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder.heads rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder.heads, Heads.productLog, Heads.incompleteGamma], fun E hE => ?_⟩
  intro env hcs t hF
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder.heads]))
  have gc := Section08_06.IncompleteGammaDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder.heads]))
  simp [rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedFormAtIntegralGammaOrder, rubi08_09Rule042XPowerTimesProductLogPowerOverLinearInProductLogClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom, gc.head, gc.dom,
    K.pow_neg_one] at hcs hF ⊢
  simp [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] at hcs
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "m" = m at *
  have hInt : ∃ k : ℤ, m + p = k := hcs.1
  have hRe : 0 ≤ (m + p).re := by
    rcases hcs.2.1 with ⟨_, h⟩ | h
    · exact h.le
    · have h' := congrArg Complex.re h
      simpa using le_of_eq h'.symm
  have hRest := hcs.2.2
  clear hcs
  casesm* _ ∧ _
  have hD : ∀ᶠ x in 𝓝 t, a * x ∈ Heads.productLogPlane := ‹_›
  have hm : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined x m := ‹_›
  have hp : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c * W (a * x)) p := ‹_›
  have ha := left_ne_zero_of_mul (wc.arg_ne _ hD.self_of_nhds
    (right_ne_zero_of_mul (K.ne_zero _ _ hp.self_of_nhds)))
  have hd : d ≠ 0 := by
    have hDen : ∀ᶠ x in 𝓝 t, d + d * W (a * x) ≠ 0 ∨
        (PowerExtension.complexWithHeads E).powDefined (d + d * W (a * x)) (-1) := ‹_›
    intro h
    exact (hDen.self_of_nhds.elim id (K.ne_zero _ _)) (by simp [h])
  have hm1 : m + 1 ≠ 0 := fun h => ‹¬m = -1› (by linear_combination h)
  have e0 : -1 + -m = -(m + 1) := by ring
  rw [e0]
  have hz : ∀ᶠ x in 𝓝 t, -(m + 1) * W (a * x) ≠ 0 := (hm.and hD).mono fun x ⟨hv, hDv⟩ =>
    mul_ne_zero (neg_ne_zero.2 hm1) (wc.ne_zero _ hDv (mul_ne_zero ha (K.ne_zero _ _ hv)))
  have h2 := hz.mono fun _ hv => (gamma_at_integer_order hv hInt hRe).1
  have h3 := hz.mono fun _ hv => (gamma_at_integer_order hv hInt hRe).2
  have h6 : ∀ᶠ x in 𝓝 t, (((¬a = 0 ∧ ¬d = 0) ∧ ¬m + 1 = 0) ∧
      ¬(FieldInterpretation.complex.withHeadInterpretation E).exp (m * W (a * x)) = 0) ∧
      ¬(PowerExtension.complexWithHeads E).pow (-(m + 1) * W (a * x)) (m + p) = 0 ∨
      (PowerExtension.complexWithHeads E).powDefined (a * d * (m + 1) * (FieldInterpretation.complex.withHeadInterpretation E).exp (m * W (a * x)) *
        (PowerExtension.complexWithHeads E).pow (-(m + 1) * W (a * x)) (m + p)) (-1) :=
    hz.mono fun x h => .inl ⟨⟨⟨⟨ha, hd⟩, hm1⟩, Complex.exp_ne_zero _⟩,
      Section08_09.cpow_ne_zero_of h _⟩
  refine ⟨by from_hyps, ?_⟩
  refine ((hasDerivAt_entire_gamma_productLog hm1 ha hm.self_of_nhds hD.self_of_nhds hp.self_of_nhds
    h2.self_of_nhds h3.self_of_nhds).mul_const d⁻¹).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show d + d * W (a * t) = d * (1 + W (a * t)) by ring, mul_inv]
    simp only [PowerExtension.complexWithHeads]
    ring
  · simp only [PowerExtension.complexWithHeads, exp_with_heads, mul_inv]
    ring

end OSR.Rubi
