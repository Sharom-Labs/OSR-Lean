module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.7 #1: rewriting as another integral. -/
theorem rubi05_03_07Rule001ArctanOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule001ArctanOfBinomialReduction.conditions
      rubi05_03_07Rule001ArctanOfBinomialReduction.body rubi05_03_07Rule001ArctanOfBinomialReduction.result
      rubi05_03_07Rule001ArctanOfBinomialReduction.integrals := by
  intro env _ t hF
  simp [rubi05_03_07Rule001ArctanOfBinomialReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (a + b * P.pow x n) ^ 2 = 0 ∨ P.powDefined
    (1 + (a + b * P.pow x n) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + a ^ 2 + 2 * a * b * P.pow x (n) + b ^ 2 * P.pow x (2 * n) = 0 ∨
    P.powDefined (1 + a ^ 2 + 2 * a * b * P.pow x n + b ^ 2 * P.pow x (2 * n)) (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    have hbaw := al.ne_zero _ _ hba
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n)
    (atc.arctan _ hbb.self_of_nhds) (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv
    ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize I.arctan (a + b * P.pow t n) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : 1 + (a + b * W2) ^ 2 = z3 at *
  field_simp
  subst hz3
  grind

/-- 5.3.7 #2: rewriting as another integral. -/
theorem rubi05_03_07Rule002ArccotOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule002ArccotOfBinomialReduction.conditions
      rubi05_03_07Rule002ArccotOfBinomialReduction.body rubi05_03_07Rule002ArccotOfBinomialReduction.result
      rubi05_03_07Rule002ArccotOfBinomialReduction.integrals := by
  intro env _ t hF
  simp [rubi05_03_07Rule002ArccotOfBinomialReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (a + b * P.pow x n)⁻¹ ^ 2 = 0 ∨ P.powDefined
    (1 + (a + b * P.pow x n)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + a ^ 2 + 2 * a * b * P.pow x (n) + b ^ 2 * P.pow x (2 * n) = 0 ∨
    P.powDefined (1 + a ^ 2 + 2 * a * b * P.pow x n + b ^ 2 * P.pow x (2 * n)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have hbaw := al.ne_zero _ _ hba
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => (a + b * P.pow v n)⁻¹)
    (atc.arctan _ hbc.self_of_nhds) ((((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _).fun_inv hbb0))).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize I.arctan ((a + b * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (a + b * W2)⁻¹ ^ 2 = (1 + (a + b * W2) ^ 2) * ((a + b * W2) ^ 2)⁻¹ := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (a + b * W2) ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (a + b * W2) ^ 2 = zW at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp
  subst hz2
  grind

end

end OSR.Rubi
