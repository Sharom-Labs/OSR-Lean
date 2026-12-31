module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules044To049AndVersion4_16Rules030To031
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-!
# The two-affine Gauss formula over the entire source chart

The lower parameter is automatically admissible for nonintegral `m`.
The head terminates for integral `n ≥ 0`; otherwise a nonnegative
normalized slope preserves its domain, including the constant case.
`OSR.Toolkit.AffineGaussWholeChart` characterizes the weakest slope
condition for the registered head on this chart.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

/-- Keep the release's result. Constant factors and zero second order
need no additional exclusion. -/
def rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart : CalculusRule :=
  {rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate with
    id := "integration.rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart"
    conditions := [.nint (.var "m"), .int (.var "n"), .ne (.var "b") (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0),
      .or (.ge (.var "n") (.int 0)) (.ge (.app2 .mul (.var "d") (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (.int 0))] }

noncomputable def rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart.heads : List HeadSemantics :=
  rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate.heads

/-- The earlier edition has the same closed form; preserve its provenance. -/
def rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart : CalculusRule :=
  {rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate with
    id := "integration.rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart"
    conditions := rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart.conditions }

noncomputable def rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart.heads : List HeadSemantics :=
  rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate.heads

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart_holds_of_laws (K : PowerDerivativeLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) (hO : ∀ u, Off (1
    - u) → Off (-u))
    (hzero : Off 0) (hp : ∀ k : ℤ, I.lt 0 (k : 𝕜) → 0 < k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart.conditions rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart.body
        rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart.result := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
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
  have horder_or_slope :
      (I.lt 0 (k : 𝕜) ∨ (k : 𝕜) = 0) ∨
      (I.lt 0 (d * (b * c + -(a * d))⁻¹) ∨ d * (b * c + -(a * d))⁻¹ = 0) := by
    have h : (I.lt 0 (k : 𝕜) ∨ (k : 𝕜) = 0) ∨
        ((¬b * c + -(a * d) = 0 ∨ P.powDefined (b * c + -(a * d)) (-1)) ∧ (I.lt 0 (d * (b * c + -(a * d))⁻¹) ∨ d = 0 ∨ b * c + -(a * d) = 0)) := by assumption
    exact h.imp_right fun h => h.2.imp_right fun h => h.elim (fun hd => by simp [hd]) (fun hd => (hD hd).elim)
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linear_combination h)
  have hb := Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast (p := m + 1)
    fun k h => hm (k - 1) (by push_cast; linear_combination h)
  generalize eD : b * c + -(a * d) = D at *
  have ho : ∀ v, P.powDefined (a + b * v) m → Off (-(d * (a + b * v) * D⁻¹)) ∨
      IsNonpositiveInteger (-(k : 𝕜)) := fun v hv => by
    rcases horder_or_slope with (hn | hn) | (hs | hs)
    · refine Or.inr ⟨k.toNat, ?_⟩
      rw [show ((k.toNat : ℕ) : 𝕜) = ((k.toNat : ℤ) : 𝕜) by push_cast; rfl,
        Int.toNat_of_nonneg (hp k hn).le]
    · exact Or.inr ⟨0, by rw [hn]; simp⟩
    · have h1 := hO _ (H.off _ _ (H.scale _ _ _ hs hv) hm)
      rw [show d * (a + b * v) * D⁻¹ = d * D⁻¹ * (a + b * v) by ring]
      exact Or.inl h1
    · rw [show d * (a + b * v) * D⁻¹ = d * D⁻¹ * (a + b * v) by ring, hs, zero_mul, neg_zero]
      exact Or.inl hzero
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

/-- The same closed form on the whole real source chart. -/
theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart.heads rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedForm.heads]) hE)
    (fun u h => by linarith) (by norm_num) fun k h => Int.cast_pos.1 h⟩

/-- The same closed form on the whole complex source chart. -/
theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart.heads rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart .complex := .of_off_all_cuts (by decide) <|
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate.heads, rubi01_01_01_02Rule048TwoLinearPowersClosedForm.heads]) hE)
    (fun u h => by
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simp only [sub_sub_cancel, sub_neg_eq_add, Complex.add_re, Complex.one_re, Complex.add_im,
        Complex.one_im, zero_add] at h ⊢
      exact h.imp (fun h => by linarith) id) (by simp) fun k h => by
      obtain ⟨-, h2⟩ := h
      simpa using h2⟩


end

theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart_holds_real :
    rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart.heads .real := by
  exact rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart_holds_real

theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart_holds_complex :
    rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart.heads .complex := by
  exact rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart_holds_complex

private theorem half_not_int (j : ℤ) : (1 / 2 : ℝ) ≠ j := by
  intro h
  have he : (2 : ℝ) * j = 1 := by linarith
  have hi : (2 : ℤ) * j = 1 := by exact_mod_cast he
  omega

private theorem complex_half_not_int (j : ℤ) : (1 / 2 : ℂ) ≠ j := by
  intro h
  exact half_not_int j (by simpa [Complex.div_re, Complex.normSq_apply] using congrArg Complex.re h)

/-- A stationary second factor with negative order is inside the wider chart. -/
theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart_instance_real :
    let env : String → ℝ := fun k => if k = "m" then 1 / 2 else if k = "n" then -1
      else if k = "a" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart.body := by
  norm_num [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff,
    half_not_int, not_exists]

/-- A stationary second factor with negative order is inside the wider chart. -/
theorem rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart_instance_complex :
    let env : String → ℂ := fun k => if k = "m" then 1 / 2 else if k = "n" then -1
      else if k = "a" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart.body := by
  norm_num [rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff,
    complex_half_not_int, not_exists]

/-- A stationary second factor with negative order is inside the wider chart. -/
theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart_instance_real :
    let env : String → ℝ := fun k => if k = "m" then 1 / 2 else if k = "n" then -1
      else if k = "a" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart.body := by
  norm_num [rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff,
    half_not_int, not_exists]

/-- A stationary second factor with negative order is inside the wider chart. -/
theorem rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart_instance_complex :
    let env : String → ℂ := fun k => if k = "m" then 1 / 2 else if k = "n" then -1
      else if k = "a" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart.body := by
  norm_num [rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormOnTheWholeSourceChart, rubi01_01_01_02Rule048TwoLinearPowersClosedFormOnTheWholeSourceChart, rubi01_01_01_02Rule048TwoLinearPowersClosedFormNondegenerate, rubi01_01_01_02Version4_16Rule030TwoLinearPowersClosedFormNondegenerate,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff,
    complex_half_not_int, not_exists]

end OSR.Rubi
