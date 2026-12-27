module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules043To044
public import OSR.Toolkit.Hypergeometric3F2Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: the rules with `₃F₂` (core v2 layout, docs/core-v2.md)

Where the inverse function has a derivative, `1 - z` for the argument `z` of the hypergeometric
functions is the radicand of a square root that is not 0, so `z` is off their cut `[1, ∞)`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {T : 𝕜 → 𝕜 → 𝕜} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- RUBI 5.1.4 #37. -/
theorem rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (H : Hypergeometric3F2DerivativeLaws I P T F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm.conditions rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm.body rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm.result := by
  intro env hc t hF
  have K := L.pow
  simp [rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, H.head3, K.pow_two,
    K.pow_neg_one, I.toInt?_eq] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m at *
  obtain ⟨he, hm, hf, -, -, hd, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have hr := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul h2 (r := fun v => 1 + -(c ^ 2 * v ^ 2)) fun v => by ring
  have h0 := (hr.1.and hr.2).mono fun v h => ic.radicand_ne_zero_of_root_ne_zero h.1 h.2
  have m1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have m2 : m + 2 ≠ 0 := fun h => hm (-2) (by push_cast; linear_combination h)
  have p1 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 1) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 1 h
  have p2 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 2) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 2 h
  have hD := (hr.1.and h0).mono fun v h => H.hypergeometric_heads_defined_off_cut hm
    (H.toPowerOffCutLaws.off_cut_of_root_ne_zero L (z := c ^ 2 * v ^ 2) (by rw [sub_eq_add_neg]; exact h.1)
      (by rw [sub_eq_add_neg]; exact h.2))
  refine ⟨⟨⟨⟨⟨⟨p1, .inl ⟨hf, m1⟩⟩, hr.1, h3, h4⟩, h2⟩, hD.mono fun v h => h.1⟩,
    ⟨⟨p2, .inl ⟨⟨hf, m1⟩, m2⟩⟩, hr.1, h3, h4⟩, hD.mono fun v h => h.2⟩, ?_⟩
  have hq : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := fun a b =>
    (((hasDerivAt_pow 2 t).const_mul b).const_add a).congr_deriv (by norm_num)
  have hR := eventually_root_div_root_const_mul_eq ic (u := fun v => 1 + -(c ^ 2 * v ^ 2))
    ((hq 1 (-c ^ 2)).congr_of_eventuallyEq (.of_forall fun v => by ring)) (hq d e) hr.1 h3
    (fun v => by linear_combination v ^ 2 * he) hd h0.self_of_nhds
  have hA := ((((ic.hasDerivAt_arcsin h2.self_of_nhds hr.2.self_of_nhds (by ring)).comp t
    ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a)
  have h := H.hasDerivAt_power_mul_inverse_sine_normal_form L (A := fun v => a + b * I.fn .arcsin (c * v)) (B := b * c) (k := c ^ 2)
    (R := fun v => I.root (1 + -(c ^ 2 * v ^ 2)) 2 * (I.root (d + e * v ^ 2) 2)⁻¹)
    (Q := fun v => -(b * c) * (I.root (1 + -(c ^ 2 * v ^ 2)) 2 * (I.root (d + e * v ^ 2) 2)⁻¹))
    hf hm h1.self_of_nhds hr.1.self_of_nhds h0.self_of_nhds
    (hA.congr_deriv (by ring)) hR (hR.mono fun v h => by simp only [h])
    (by ring)
  refine (h.congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv ?_
  rw [mul_right_comm (I.root _ 2), mul_inv_cancel₀ hr.2.self_of_nhds, one_mul]

theorem rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm.heads rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm.heads, Heads.hypergeometricPFQ, Heads.hypergeometric2F1], fun E hE =>
    rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
      (.real (by simp [rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm.heads]) (by simp [rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm.heads]) hE)⟩

theorem rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm.heads rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm.heads, Heads.hypergeometricPFQ, Heads.hypergeometric2F1], fun E hE =>
    rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
      (.complex (by simp [rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm.heads]) (by simp [rubi05_01_04Rule043XPowerTimesLinearInArcsinOverSqrtQuadraticBinomialClosedForm.heads]) hE)⟩

/-- RUBI 5.1.4 #38. -/
theorem rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (H : Hypergeometric3F2DerivativeLaws I P T F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm.conditions rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm.body rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm.result := by
  intro env hc t hF
  have K := L.pow
  simp [rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, H.head3, K.pow_two,
    K.pow_neg_one, I.toInt?_eq] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m at *
  obtain ⟨he, hm, hf, -, -, hd, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have hr := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (h2.mono fun v h => (ic.arccos_iff _).1 h)
    (r := fun v => 1 + -(c ^ 2 * v ^ 2)) fun v => by ring
  have h0 := (hr.1.and hr.2).mono fun v h => ic.radicand_ne_zero_of_root_ne_zero h.1 h.2
  have m1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have m2 : m + 2 ≠ 0 := fun h => hm (-2) (by push_cast; linear_combination h)
  have p1 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 1) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 1 h
  have p2 : ∀ᶠ v in 𝓝 t, P.powDefined (f * v) (m + 2) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 2 h
  have hD := (hr.1.and h0).mono fun v h => H.hypergeometric_heads_defined_off_cut hm
    (H.toPowerOffCutLaws.off_cut_of_root_ne_zero L (z := c ^ 2 * v ^ 2) (by rw [sub_eq_add_neg]; exact h.1)
      (by rw [sub_eq_add_neg]; exact h.2))
  refine ⟨⟨⟨⟨⟨⟨p1, .inl ⟨hf, m1⟩⟩, h2⟩, hr.1, h3, h4⟩, hD.mono fun v h => h.1⟩,
    ⟨⟨p2, .inl ⟨⟨hf, m1⟩, m2⟩⟩, hr.1, h3, h4⟩, hD.mono fun v h => h.2⟩, ?_⟩
  have hq : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := fun a b =>
    (((hasDerivAt_pow 2 t).const_mul b).const_add a).congr_deriv (by norm_num)
  have hR := eventually_root_div_root_const_mul_eq ic (u := fun v => 1 + -(c ^ 2 * v ^ 2))
    ((hq 1 (-c ^ 2)).congr_of_eventuallyEq (.of_forall fun v => by ring)) (hq d e) hr.1 h3
    (fun v => by linear_combination v ^ 2 * he) hd h0.self_of_nhds
  have hA := ((((ic.hasDerivAt_arccos h2.self_of_nhds hr.2.self_of_nhds (by ring)).comp t
    ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a)
  have h := H.hasDerivAt_power_mul_inverse_sine_normal_form L (A := fun v => a + b * I.fn .arccos (c * v)) (B := -(b * c)) (k := c ^ 2)
    (R := fun v => I.root (1 + -(c ^ 2 * v ^ 2)) 2 * (I.root (d + e * v ^ 2) 2)⁻¹)
    (Q := fun v => -(-(b * c)) * (I.root (1 + -(c ^ 2 * v ^ 2)) 2 * (I.root (d + e * v ^ 2) 2)⁻¹))
    hf hm h1.self_of_nhds hr.1.self_of_nhds h0.self_of_nhds
    (hA.congr_deriv (by ring)) hR (hR.mono fun v h => by simp only [h])
    (by ring)
  refine (h.congr_of_eventuallyEq (.of_forall fun v => by ring)).congr_deriv ?_
  rw [mul_right_comm (I.root _ 2), mul_inv_cancel₀ hr.2.self_of_nhds, one_mul]

theorem rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm.heads rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm.heads, Heads.hypergeometricPFQ, Heads.hypergeometric2F1], fun E hE =>
    rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)
      (.real (by simp [rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm.heads]) (by simp [rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm.heads]) hE)⟩

theorem rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm.heads rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm.heads, Heads.hypergeometricPFQ, Heads.hypergeometric2F1], fun E hE =>
    rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)
      (.complex (by simp [rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm.heads]) (by simp [rubi05_01_04Rule044XPowerTimesLinearInArccosOverSqrtQuadraticBinomialClosedForm.heads]) hE)⟩

end OSR.Rubi
