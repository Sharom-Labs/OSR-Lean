module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules044To049AndVersion4_16Rules030To031
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Gauss primitives with written coefficient and parameter restrictions

A stationary second affine factor is allowed in the polynomial Gauss chart.
The first chart needs the rising Gauss parameter to avoid nonpositive integers.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- The Gauss chart without coefficient and order selectors. -/
def rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters : CalculusRule := { rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate with
  id := "integration.rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:27"
  conditions := [.or (.nint (.var "n")) (.gt (.var "n") (.int (-1))),
    .gt (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.app2 .mul (.var "b") (.var "c")) (.int (-1)))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .nint (.var "m")] }

/-- The original Gauss head. -/
noncomputable def rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.heads : List HeadSemantics := rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate.heads

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (hOrder : ∀ k : ℕ, ¬I.lt (-1) ((-(k : ℤ) - 1 : ℤ) : 𝕜)) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.conditions rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.body rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.result := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨hn, hscale, hB0, hC0, hD0, hm⟩ := hcs
  have hl : I.lt 0 (-(d * (c⁻¹ * b⁻¹))) := hscale.2
  have hb : b ≠ 0 := by tauto
  have hc : c ≠ 0 := by tauto
  have hd : d ≠ 0 := by tauto
  have hB : ¬IsNonpositiveInteger (n + 1) := by
    rintro ⟨k, hk⟩
    have eqn : n = (-(k : ℤ) - 1 : ℤ) := by push_cast; linear_combination hk
    rcases hn with h | h
    · exact h _ eqn
    · rw [eqn] at h
      exact hOrder k h
  have hn1 : n + 1 ≠ 0 := fun hz => hB ⟨0, by simpa using hz⟩
  have e1 : ∀ v, 1 - (1 + d * v * c⁻¹) = -(d * (c⁻¹ * b⁻¹)) * (b * v) := fun v => by
    field_simp; ring
  obtain ⟨hF1, hF2⟩ := hF
  have p1 := hF1.self_of_nhds
  have p2 := hF2.self_of_nhds
  have u0 := K.ne_zero _ _ p2
  have off : ∀ v, P.powDefined (b * v) m → Off (1 + d * v * c⁻¹) := fun v hv => by
    have := H.off _ _ (H.scale _ _ _ hl hv) hm
    rwa [← e1, sub_sub_cancel] at this
  obtain ⟨d1, e2⟩ := A.mul_base _ (b * t) m (Or.inr hl) (H.scale _ _ _ hl p1) p1
  have hL := A.ne_zero _ _ d1
  refine ⟨⟨⟨hF2.mono fun v hv => K.defined_add_one hv, ⟨.inl ⟨hb, hc⟩, d1⟩,
    .inl ⟨⟨hd, hn1⟩, hL⟩⟩, .inl hc,
    hF1.mono fun v hv => .inl ⟨by ring, hB, .inl (off v hv)⟩⟩, ?_⟩
  have h := (H.hasDerivAt_factor_mul (a := -m) (b := n + 1) (c := n + 2) (p := m) (ρ := d * (c + d * t)⁻¹)
    (y := fun v => P.pow (c + d * v) (n + 1)) (z := fun v => 1 + d * v * c⁻¹) hB (by ring) (by ring)
    (off t p1) ((K.hasDerivAt_affine_pow_div (K.defined_add_one p2)).congr_deriv (by field_simp))
    ((((hasDerivAt_id' t).const_mul d).mul_const c⁻¹).const_add 1 |>.congr_deriv (by
      field_simp))).const_mul
      ((P.pow (-(d * (c⁻¹ * b⁻¹))) m)⁻¹ * ((n + 1)⁻¹ * d⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  rw [e1, e2, K.pow_add_one n u0]
  generalize P.pow (-(d * (c⁻¹ * b⁻¹))) m = L at *
  field_simp

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters_holds_real : rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.heads .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.heads, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate.heads, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm.heads]) hE)
    (fun k h => by
      change (-1 : ℝ) < ((-(k : ℤ) - 1 : ℤ) : ℝ) at h
      exact (by omega : ¬(-1 : ℤ) < -(k : ℤ) - 1) (by exact_mod_cast h))⟩

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters_holds_complex : rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.heads, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate.heads, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm.heads]) hE)
    (fun k h => by
      obtain ⟨-, h⟩ := h
      simp at h
      exact (not_lt_of_ge (Nat.cast_nonneg k)) h)⟩

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters_instance_real :
    let env : String → ℝ := fun k => if k = "n" then 0 else if k = "m" then 1 / 2 else if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1/2) rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.body := by
  norm_num [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]
  rintro j hj
  have H : (2 * j : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℝ) * j = 1 by linear_combination -2 * hj)
  omega

theorem rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters_instance_complex :
    let env : String → ℂ := fun k => if k = "n" then 0 else if k = "m" then 1 / 2 else if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1/2) rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters.body := by
  norm_num [rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormWithWrittenGaussParameters, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedFormNondegenerate, rubi01_01_01_02Rule045XPowerTimesLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]
  rintro j hj
  have H : (2 * j : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℂ) * j = 1 by linear_combination -2 * hj)
  omega

/-- The Gauss chart without coefficient and order selectors. -/
def rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters : CalculusRule := { rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate with
  id := "integration.rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:30"
  conditions := [.nint (.var "m"),
    .int (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0),
    .or (.ge (.var "n") (.int 0)) (.ge (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (.int 0))] }

/-- The original Gauss head. -/
noncomputable def rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.heads : List HeadSemantics := rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate.heads

theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) (hO : ∀ u,
    Off (1 - u) → Off (-u))
    (hp : ∀ k : ℤ, I.lt 0 (k : 𝕜) → 0 ≤ k) (hz0 : Off 0) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.conditions rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.body
        rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.result := by
  intro env hcs t hF
  simp [rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have hm : ∀ k : ℤ, m ≠ k := by assumption
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = k := by assumption
  have hb0 : b ≠ 0 := by assumption
  have hA : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * v) m := by assumption
  have hC : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) k := by assumption
  have hD : b * c + -(a * d) ≠ 0 := by assumption
  have hl : (I.lt 0 (k : 𝕜) ∨ (k : 𝕜) = 0) ∨
      (I.lt 0 (d * (b * c + -(a * d))⁻¹) ∨ d = 0) := by
    rcases (by assumption : (I.lt 0 (k : 𝕜) ∨ (k : 𝕜) = 0) ∨ _ ∧
      (I.lt 0 (d * (b * c + -(a * d))⁻¹) ∨ d = 0 ∨ b * c + -(a * d) = 0)) with h | h
    · exact .inl h
    · exact .inr (h.2.imp_right (fun H => H.resolve_right hD))
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have hb := Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast (p := m + 1)
    fun k h => hm (k - 1) (by push_cast; linear_combination h)
  generalize eD : b * c + -(a * d) = D at *
  have ho : ∀ v, P.powDefined (a + b * v) m → Off (-(d * (a + b * v) * D⁻¹)) ∨
      IsNonpositiveInteger (-(k : 𝕜)) := fun v hv => by
    rcases hl with h | h
    · have hk : 0 ≤ k := h.elim (hp k) (fun e => le_of_eq (Int.cast_eq_zero.mp e).symm)
      refine Or.inr ⟨k.toNat, ?_⟩
      have h1 := Int.toNat_of_nonneg hk
      rw [show ((k.toNat : ℕ) : 𝕜) = ((k.toNat : ℤ) : 𝕜) by push_cast; rfl, h1]
    · rw [show d * (a + b * v) * D⁻¹ = d * D⁻¹ * (a + b * v) by ring]
      rcases h with hp' | hz
      · exact .inl (hO _ (H.off _ _ (H.scale _ _ _ hp' hv) hm))
      · simpa [hz] using Or.inl hz0
  have p1 := hA.self_of_nhds
  have hA0 := K.ne_zero _ _ p1
  have d1 : P.powDefined D k := K.int_defined _ _ hD
  have d2 : P.powDefined b (k + 1) := by exact_mod_cast K.int_defined _ (k + 1) hb0
  have e1 : P.pow b (k + 1) = b ^ k * b := by rw [K.pow_add_one _ hb0, K.pow_int]
  have d3 : P.pow b (k + 1) ≠ 0 := by rw [e1]; exact mul_ne_zero (zpow_ne_zero _ hb0) hb0
  have hy := K.hasDerivAt_comp_div (f := fun v => a + b * v) (K.defined_add_one p1)
    (((hasDerivAt_id' t).const_mul b).const_add a)
  have hz : HasDerivAt (fun v => -(d * (a + b * v) * D⁻¹)) (-(d * b * D⁻¹)) t := by
    simpa using ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul d |>.mul_const
        D⁻¹).fun_neg
  obtain ⟨F', h1, h2⟩ := H.deriv (-(k : 𝕜)) (m + 1) _ hb (ho t p1)
  have e2 : 1 - -(d * (a + b * t) * D⁻¹) = b * (c + d * t) * D⁻¹ := by
    field_simp
    rw [← eD]; ring
  rw [e2, neg_neg, K.pow_int] at h2
  have hs : ∀ v, F (-(k : 𝕜)) (m + 1) (m + 2) v = F (-(k : 𝕜)) (m + 1) (m + 1 + 1) v := fun v => by
    rw [show m + 2 = m + 1 + 1 by ring]
  have hdom : ∀ᶠ v in 𝓝 t, Hypergeometric2F1Domain Off (-(k : 𝕜)) (m + 1) (m + 2)
      (-(d * (a + b * v) * D⁻¹)) := hA.mono fun v hv => Or.inl ⟨by ring, hb, ho v hv⟩
  refine ⟨by
    refine ⟨⟨⟨d1, hA.mono fun v hv => K.defined_add_one hv⟩, ?_⟩, ?_, hdom⟩ <;> simp_all, ?_⟩
  simp only [hs, e1]
  refine (((hy.const_mul _).mul_const _).fun_mul (h1.comp t hz)).congr_deriv ?_
  simp only [Function.comp, K.pow_add_one _ hA0, K.pow_int]
  simp only [mul_zpow, inv_zpow] at h2
  have z1 := zpow_ne_zero k hb0
  have z2 := zpow_ne_zero k hD
  generalize P.pow (a + b * t) m = X
  generalize F (-(k : 𝕜)) (m + 1) (m + 1 + 1) (-(d * (a + b * t) * D⁻¹)) = W at *
  generalize b ^ k = B₁, D ^ k = D₁, (c + d * t) ^ k = C₁ at *
  have h5 : X * D₁ * B₁⁻¹ * (m + 1)⁻¹ * ((m + 1) * (B₁ * C₁ * D₁⁻¹)) = X * C₁ := by field_simp
  rw [← h5, ← h2]
  field_simp
  ring

/-- RUBI 1.1.1.2 #30 for `n ≥ 0` or `d/(b c - a d) ≥ 0`, over ℝ. -/
theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters_holds_real :
    rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.heads .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.heads, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm.heads]) hE)
    (fun u h => by linarith) (fun k h => (Int.cast_pos.1 h).le) (by norm_num)⟩

/-- RUBI 1.1.1.2 #30 for `n ≥ 0` or `d/(b c - a d) ≥ 0`, over ℂ. -/
theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters_holds_complex :
    rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.heads, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm.heads]) hE)
    (fun u h => by
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simp only [sub_sub_cancel, sub_neg_eq_add, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, zero_add] at h ⊢
      exact h.imp (fun h => by linarith) id) (fun k h => by
      obtain ⟨-, h2⟩ := h
      exact (by simpa using h2 : 0 < k).le) (by norm_num [Complex.mem_slitPlane_iff])⟩

theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters_instance_real :
    let env : String → ℝ := fun k => if k = "n" then 0 else if k = "d" then 0 else if k = "m" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.body := by
  norm_num [rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]
  rintro j hj
  have H : (2 * j : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℝ) * j = 1 by linear_combination -2 * hj)
  omega

theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters_instance_complex :
    let env : String → ℂ := fun k => if k = "n" then 0 else if k = "d" then 0 else if k = "m" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 0) rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters.body := by
  norm_num [rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormWithWrittenGaussParameters, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]
  rintro j hj
  have H : (2 * j : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℂ) * j = 1 by linear_combination -2 * hj)
  omega

/-- The Gauss chart without coefficient and order selectors. -/
def rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters : CalculusRule := { rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate with
  id := "integration.rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:48"
  conditions := [.nint (.var "m"),
    .int (.var "n"),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0),
    .or (.ge (.var "n") (.int 0)) (.ge (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (.int 0))] }

/-- The original Gauss head. -/
noncomputable def rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.heads : List HeadSemantics := rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate.heads

theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) (hO : ∀ u, Off (1
    - u) → Off (-u))
    (hp : ∀ k : ℤ, I.lt 0 (k : 𝕜) → 0 ≤ k) (hz0 : Off 0) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.conditions rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.body
        rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.result := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  have hm : ∀ k : ℤ, m ≠ k := by assumption
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = k := by assumption
  have hb0 : b ≠ 0 := by assumption
  have hA : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * v) m := by assumption
  have hC : ∀ᶠ v in 𝓝 t, P.powDefined (c + d * v) k := by assumption
  have hD : b * c + -(a * d) ≠ 0 := by assumption
  have hl : (I.lt 0 (k : 𝕜) ∨ (k : 𝕜) = 0) ∨
      (I.lt 0 (d * (b * c + -(a * d))⁻¹) ∨ d = 0) := by
    rcases (by assumption : (I.lt 0 (k : 𝕜) ∨ (k : 𝕜) = 0) ∨ _ ∧
      (I.lt 0 (d * (b * c + -(a * d))⁻¹) ∨ d = 0 ∨ b * c + -(a * d) = 0)) with h | h
    · exact .inl h
    · exact .inr (h.2.imp_right (fun H => H.resolve_right hD))
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have hb := Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast (p := m + 1)
    fun k h => hm (k - 1) (by push_cast; linear_combination h)
  generalize eD : b * c + -(a * d) = D at *
  have ho : ∀ v, P.powDefined (a + b * v) m → Off (-(d * (a + b * v) * D⁻¹)) ∨
      IsNonpositiveInteger (-(k : 𝕜)) := fun v hv => by
    rcases hl with h | h
    · have hk : 0 ≤ k := h.elim (hp k) (fun e => le_of_eq (Int.cast_eq_zero.mp e).symm)
      refine Or.inr ⟨k.toNat, ?_⟩
      have h1 := Int.toNat_of_nonneg hk
      rw [show ((k.toNat : ℕ) : 𝕜) = ((k.toNat : ℤ) : 𝕜) by push_cast; rfl, h1]
    · rw [show d * (a + b * v) * D⁻¹ = d * D⁻¹ * (a + b * v) by ring]
      rcases h with hp' | hz
      · exact .inl (hO _ (H.off _ _ (H.scale _ _ _ hp' hv) hm))
      · simpa [hz] using Or.inl hz0
  have p1 := hA.self_of_nhds
  have hA0 := K.ne_zero _ _ p1
  have d1 : P.powDefined D k := K.int_defined _ _ hD
  have d2 : P.powDefined b (k + 1) := by exact_mod_cast K.int_defined _ (k + 1) hb0
  have e1 : P.pow b (k + 1) = b ^ k * b := by rw [K.pow_add_one _ hb0, K.pow_int]
  have d3 : P.pow b (k + 1) ≠ 0 := by rw [e1]; exact mul_ne_zero (zpow_ne_zero _ hb0) hb0
  have hy := K.hasDerivAt_comp_div (f := fun v => a + b * v) (K.defined_add_one p1)
    (((hasDerivAt_id' t).const_mul b).const_add a)
  have hz : HasDerivAt (fun v => -(d * (a + b * v) * D⁻¹)) (-(d * b * D⁻¹)) t := by
    simpa using ((((hasDerivAt_id' t).const_mul b).const_add a).const_mul d |>.mul_const
        D⁻¹).fun_neg
  obtain ⟨F', h1, h2⟩ := H.deriv (-(k : 𝕜)) (m + 1) _ hb (ho t p1)
  have e2 : 1 - -(d * (a + b * t) * D⁻¹) = b * (c + d * t) * D⁻¹ := by
    field_simp
    rw [← eD]; ring
  rw [e2, neg_neg, K.pow_int] at h2
  have hs : ∀ v, F (-(k : 𝕜)) (m + 1) (m + 2) v = F (-(k : 𝕜)) (m + 1) (m + 1 + 1) v := fun v => by
    rw [show m + 2 = m + 1 + 1 by ring]
  have hdom : ∀ᶠ v in 𝓝 t, Hypergeometric2F1Domain Off (-(k : 𝕜)) (m + 1) (m + 2)
      (-(d * (a + b * v) * D⁻¹)) := hA.mono fun v hv => Or.inl ⟨by ring, hb, ho v hv⟩
  refine ⟨by
    refine ⟨⟨⟨d1, hA.mono fun v hv => K.defined_add_one hv⟩, ?_⟩, ?_, hdom⟩ <;> simp_all, ?_⟩
  simp only [hs, e1]
  refine (((hy.const_mul _).mul_const _).fun_mul (h1.comp t hz)).congr_deriv ?_
  simp only [Function.comp, K.pow_add_one _ hA0, K.pow_int]
  simp only [mul_zpow, inv_zpow] at h2
  have z1 := zpow_ne_zero k hb0
  have z2 := zpow_ne_zero k hD
  generalize P.pow (a + b * t) m = X
  generalize F (-(k : 𝕜)) (m + 1) (m + 1 + 1) (-(d * (a + b * t) * D⁻¹)) = W at *
  generalize b ^ k = B₁, D ^ k = D₁, (c + d * t) ^ k = C₁ at *
  have h5 : X * D₁ * B₁⁻¹ * (m + 1)⁻¹ * ((m + 1) * (B₁ * C₁ * D₁⁻¹)) = X * C₁ := by field_simp
  rw [← h5, ← h2]
  field_simp
  ring

/-- RUBI release 1.1.1.2 #48 for `b c - a d ≠ 0`, and `n ≥ 0` or `d/(b c - a d) ≥ 0`, over ℝ. -/
theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters_holds_real :
    rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.heads .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedForm.heads]) hE)
    (fun u h => by linarith) (fun k h => (Int.cast_pos.1 h).le) (by norm_num)⟩

/-- RUBI release 1.1.1.2 #48 for `b c - a d ≠ 0`, and `n ≥ 0` or `d/(b c - a d) ≥ 0`, over ℂ. -/
theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters_holds_complex :
    rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedForm.heads]) hE)
    (fun u h => by
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simp only [sub_sub_cancel, sub_neg_eq_add, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, zero_add] at h ⊢
      exact h.imp (fun h => by linarith) id) (fun k h => by
      obtain ⟨-, h2⟩ := h
      exact (by simpa using h2 : 0 < k).le) (by norm_num [Complex.mem_slitPlane_iff])⟩

theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters_instance_real :
    let env : String → ℝ := fun k => if k = "n" then 0 else if k = "d" then 0 else if k = "m" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 0) rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.body := by
  norm_num [rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]
  rintro j hj
  have H : (2 * j : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℝ) * j = 1 by linear_combination -2 * hj)
  omega

theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters_instance_complex :
    let env : String → ℂ := fun k => if k = "n" then 0 else if k = "d" then 0 else if k = "m" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 0) rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters.body := by
  norm_num [rubi01_01_01_02Rule048TwoLinearPowersClosedFormWithWrittenGaussParameters, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate, rubi01_01_01_02Rule048TwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]
  rintro j hj
  have H : (2 * j : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℂ) * j = 1 by linear_combination -2 * hj)
  omega

end OSR.Rubi
