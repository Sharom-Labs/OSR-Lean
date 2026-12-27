module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRule022
public import OSR.Toolkit.Hypergeometric3F2Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: the rules with `₃F₂` (core v2 layout, docs/core-v2.md)

Where the inverse function has a derivative, `1 - z` for the argument `z` of the hypergeometric
functions is the radicand of a square root that is not 0, so `z` is off their cut `[1, ∞)`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {T : 𝕜 → 𝕜 → 𝕜} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- RUBI 7.1.4 #19. -/
theorem rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (H : Hypergeometric3F2DerivativeLaws I P T F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.conditions rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.body rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.result := by
  intro env hc t hF
  have K := L.pow
  simp [rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, H.head3, K.pow_two,
    K.pow_neg_one, I.toInt?_eq] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m at *
  obtain ⟨he, hm, hf, -, -, hd, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have hr := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun v => c * v) h2 (r := fun v => 1 + c ^ 2 * v ^ 2) fun v => by ring
  have h0 := (hr.1.and hr.2).mono fun v h => ic.radicand_ne_zero_of_root_ne_zero h.1 h.2
  have m1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have m2 : m + 2 ≠ 0 := fun h => hm (-2) (by push_cast; linear_combination h)
  have p1 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 1) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 1 h
  have p2 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 2) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 2 h
  have hD := (hr.1.and h0).mono fun v h => H.hypergeometric_heads_defined_off_cut hm
    (H.toPowerOffCutLaws.off_cut_of_root_ne_zero L (z := -(c ^ 2 * v ^ 2)) (by rw [sub_neg_eq_add]; exact h.1)
      (by rw [sub_neg_eq_add]; exact h.2))
  refine ⟨⟨⟨⟨⟨⟨p1, .inl ⟨hf, m1⟩⟩, hr.1, h3, h4⟩, h2⟩, hD.mono fun v h => h.1⟩,
    ⟨⟨p2, .inl ⟨⟨hf, m1⟩, m2⟩⟩, hr.1, h3, h4⟩, hD.mono fun v h => h.2⟩, ?_⟩
  have hq : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := fun a b =>
    (((hasDerivAt_pow 2 t).const_mul b).const_add a).congr_deriv (by norm_num)
  have hR := eventually_root_div_root_const_mul_eq ic (u := fun v => 1 + c ^ 2 * v ^ 2)
    ((hq 1 (c ^ 2)).congr_of_eventuallyEq (.of_forall fun v => by ring)) (hq d e) hr.1 h3
    (fun v => by linear_combination v ^ 2 * he) hd h0.self_of_nhds
  have hA := ((((ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) h2.self_of_nhds (by ring)).comp t
    ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a)
  have h := H.hasDerivAt_power_mul_inverse_sine_normal_form L (A := fun v => a + b * I.fn .arcsinh (c * v)) (B := b * c) (k := -c ^ 2)
    (R := fun v => I.root (1 + c ^ 2 * v ^ 2) 2 * (I.root (d + e * v ^ 2) 2)⁻¹)
    (Q := fun v => -(b * c) * (I.root (1 + c ^ 2 * v ^ 2) 2 * (I.root (d + e * v ^ 2) 2)⁻¹))
    hf hm h1.self_of_nhds (by simpa using hr.1.self_of_nhds) (by simpa using h0.self_of_nhds)
    (hA.congr_deriv (by simp only [neg_mul, neg_neg]; ring)) hR (hR.mono fun v h => by simp only [h])
    (by ring)
  simp only [neg_mul, neg_neg] at h
  refine (h.congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv ?_
  rw [mul_right_comm (I.root _ 2), mul_inv_cancel₀ hr.2.self_of_nhds, one_mul]

theorem rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.heads rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.heads, Heads.hypergeometricPFQ, Heads.hypergeometric2F1], fun E hE =>
    rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
      (.real (by simp [rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.heads]) (by simp [rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.heads]) hE)⟩

theorem rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.heads rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.heads, Heads.hypergeometricPFQ, Heads.hypergeometric2F1], fun E hE =>
    rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
      (.complex (by simp [rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.heads]) (by simp [rubi07_01_04Rule022XPowerTimesLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.heads]) hE)⟩

end OSR.Rubi
