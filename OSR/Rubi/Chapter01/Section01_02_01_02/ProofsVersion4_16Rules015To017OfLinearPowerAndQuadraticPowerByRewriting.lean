module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules004To026WithPowersOfLinear
public import OSR.Toolkit.HalfIntegerExponentLaws
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- `rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting` with the condition `c ≠ 0`. -/
def rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting with
    id := rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1))))] ++ [.ne (.var "c") (.int 0)] }

theorem rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate.body
      rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate.result
      rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate, rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, hn⟩ := exists_eq_intCast_of_toInt? hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain rfl : m = ((2 * n : ℤ) : 𝕜) := by
    push_cast
    field_simp at hn
    linear_combination hn
  rw [hn]
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have he : e ≠ 0 := by
    rintro rfl
    have : d = 0 := by simpa [hc] using h1
    simp [this] at hD0
  have hcn : P.pow c (n : 𝕜) ≠ 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  refine ⟨hQ.mono fun x hx => K.defined_add_int _ hx, fun Φ hΦ =>
    ⟨⟨K.int_defined _ _ he, K.int_defined _ _ hc, Or.inl hcn⟩, ?_⟩⟩
  convert hΦ.const_mul (P.pow e ((2 * n : ℤ) : 𝕜) * (P.pow c (n : 𝕜))⁻¹) using 1
  have hs := congrArg (· ^ n) (Toolkit.mul_linear_sq_eq_mul_quadratic (by norm_num) hc h0 h1 t)
  have hsq : ∀ u : 𝕜, (u ^ 2) ^ n = u ^ (2 * n) := fun u => by
    rw [← zpow_natCast, ← zpow_mul]; norm_cast
  simp only [mul_zpow, hsq] at hs
  rw [K.pow_add_int _ _ _ hQn]
  simp only [K.pow_int] at hcn ⊢
  have hk := mul_inv_cancel₀ hcn
  generalize (c ^ n)⁻¹ = k at hk ⊢
  linear_combination P.pow (a + b * t + c * t ^ 2) p * k * hs -
    P.pow (a + b * t + c * t ^ 2) p * (d + e * t) ^ (2 * n) * hk

theorem rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts

/-- `rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting` with the condition `c ≠ 0`. -/
def rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting with
    id := rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))] ++ [.ne (.var "c") (.int 0)] }

theorem rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate.body
      rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate.result
      rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate, rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, hn⟩ := exists_eq_intCast_of_toInt? hm
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  obtain ⟨k, rfl, hk⟩ : ∃ k : 𝕜, m = k + 1 ∧ k = ((2 * n : ℤ) : 𝕜) := by
    refine ⟨m + -1, by ring, ?_⟩
    push_cast
    field_simp at hn
    linear_combination hn
  simp only [add_neg_cancel_right] at hn ⊢
  rw [hn]; subst hk
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have he : e ≠ 0 := by
    rintro rfl
    have : d = 0 := by simpa [hc] using h1
    simp [this] at hD0
  have hcn : P.pow c (n : 𝕜) ≠ 0 := by rw [K.pow_int]; exact zpow_ne_zero _ hc
  refine ⟨hQ.mono fun x hx => K.defined_add_int _ hx, fun Φ hΦ =>
    ⟨⟨K.int_defined _ _ he, K.int_defined _ _ hc, Or.inl hcn⟩, ?_⟩⟩
  convert hΦ.const_mul (P.pow e ((2 * n : ℤ) : 𝕜) * (P.pow c (n : 𝕜))⁻¹) using 1
  have hs := congrArg (· ^ n) (Toolkit.mul_linear_sq_eq_mul_quadratic (by norm_num) hc h0 h1 t)
  have hsq : ∀ u : 𝕜, (u ^ 2) ^ n = u ^ (2 * n) := fun u => by
    rw [← zpow_natCast, ← zpow_mul]; norm_cast
  simp only [mul_zpow, hsq] at hs
  rw [K.pow_add_int _ _ _ hQn, K.pow_add_one _ hD0]
  simp only [K.pow_int] at hcn ⊢
  have hk := mul_inv_cancel₀ hcn
  generalize (c ^ n)⁻¹ = k at hk ⊢
  linear_combination (d + e * t) * P.pow (a + b * t + c * t ^ 2) p * k * hs -
    (d + e * t) * P.pow (a + b * t + c * t ^ 2) p * (d + e * t) ^ (2 * n) * hk

theorem rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts

theorem Section01_02_01_02.powAddLawForNonintegerExponent_real : Toolkit.PowAddLawForNonintegerExponent FieldInterpretation.real PowerExtension.real := by
  rintro u m q hm (hu | ⟨-, n, hn⟩)
  · exact ⟨Or.inl hu, (Real.rpow_pos_of_pos hu _).ne', Real.rpow_add hu _ _⟩
  · exact absurd ((FieldInterpretation.real.toInt?_eq _ _).2 hn) (hm n)

theorem Section01_02_01_02.powAddLawForNonintegerExponent_complex : Toolkit.PowAddLawForNonintegerExponent FieldInterpretation.complex PowerExtension.complex := by
  rintro u m q hm (hu | ⟨-, n, hn⟩)
  · have h0 := Complex.slitPlane_ne_zero hu
    exact ⟨Or.inl hu, by simp [PowerExtension.complex, Complex.cpow_eq_zero_iff, h0],
      Complex.cpow_add _ _ h0⟩
  · exact absurd ((FieldInterpretation.complex.toInt?_eq _ _).2 hn) (hm n)

/-- `rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting` with the condition `c ≠ 0`. -/
def rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting with
    id := rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "p"),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .nint (.var "m")] ++ [.ne (.var "c") (.int 0)] }

theorem rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (E : Toolkit.PowAddLawForNonintegerExponent I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate.conditions rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate.body
      rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate.result
      rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate, rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, -, h1, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hE := hD.mono fun v hv => E _ _ (2 * p) hm hv
  have hmp : ∀ᶠ v in 𝓝 t, P.powDefined (d + e * v) (m + 2 * p) :=
    hD.mono fun v hv => (E _ _ (m + 2 * p) hm hv).1
  refine ⟨hmp, fun Φ hΦ => ⟨⟨hQ, hE.mono fun v hv => hv.1, hE.mono fun v hv => Or.inl hv.2.1⟩, ?_⟩⟩
  obtain ⟨hE1, hE2, hE3⟩ := hE.self_of_nhds
  have hDn := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have hrel : (b + 2 * c * t) * (d + e * t) = 2 * e * (a + b * t + c * t ^ 2) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hc)
    linear_combination (b + 2 * c * t) * h1 + e * h0
  have h := ((K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_trinomial a b c t)).mul ((K.hasDerivAt_affine_pow_div hE1).inv hE2)).mul hΦ
  convert h using 1
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [hE3]
  generalize P.pow (d + e * t) (2 * p) = V at hE2 ⊢
  generalize P.pow (d + e * t) m = U
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  have hz : p * W * (b + 2 * c * t) / (a + b * t + c * t ^ 2) * V⁻¹ +
      W * (-(2 * p * e * V / (d + e * t)) / V ^ 2) = 0 := by
    have hVi := mul_inv_cancel₀ hE2
    have hDi := mul_inv_cancel₀ hDn
    have hQi := mul_inv_cancel₀ hQn
    simp only [div_eq_mul_inv, sq, mul_inv]
    generalize V⁻¹ = Vi at hVi ⊢
    generalize (d + e * t)⁻¹ = Di at hDi ⊢
    generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
    clear * - hVi hDi hQi hrel
    grind
  rw [hz]
  field_simp
  ring

theorem rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real : rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_02_01_02.powAddLawForNonintegerExponent_real

theorem rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts : rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_02_01_02.powAddLawForNonintegerExponent_complex

theorem rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_complex : rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts

end

/-! Rules that only undo a linear substitution. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule015LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule016LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate) rfl []
    (by simp [rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting, rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate]) (by simp)
    rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingNondegenerate_holds_real.off_all_cuts_real
