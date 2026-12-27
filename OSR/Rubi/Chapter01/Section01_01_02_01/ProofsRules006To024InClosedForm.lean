module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules006To024
public import OSR.Toolkit.Elliptic
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.1: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x²)^(-n/4) dx` for `n = 1, 3, 5` and `a > 0`.  With `y = √(±b/a) x` the integrand is
`a^(-n/4) (1 ± y²)^(-n/4)`, and the results are `EllipticE` and `EllipticF` at half the angle
`arctan y` or `arcsin y`, with the parameter `2` (`EllipticIntegralDerivativeLaws.half_arctan_deriv`,
`half_arcsin_deriv`). -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdE : EllipticEHeadHasItsMeaning I E DE)
    (A : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm.conditions rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm.body rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, ⟨⟨-, hc1⟩, hq0⟩, -⟩ := hcs
  have hq2 := R.sq _ hc1
  generalize I.root (b * a⁻¹) 2 = q at *
  have ha0 := (R.pos _ ha).2
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  have h4 : (4 : 𝕜) ≠ 0 := by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hr : ∀ v, a + b * v ^ 2 = a * (1 + (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp
  simp only [hr] at hF ⊢
  obtain ⟨⟨-, hF⟩, -⟩ := hF
  have hs : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + (q * v) ^ 2) 2 ∧ 1 + (q * v) ^ 2 ≠ 0 ∧
      P.powDefined a (5 * 4⁻¹) ∧ P.pow a (5 * 4⁻¹) ≠ 0 ∧
      P.pow (a * (1 + (q * v) ^ 2)) (5 * 4⁻¹) = P.pow a (5 * 4⁻¹) * P.pow (1 + (q * v) ^ 2) (5 * 4⁻¹) :=
    hF.mono fun v hv => by
      have hv := hv.resolve_left fun ⟨k, hk, _⟩ =>
        R.not_quarter 5 k (by decide) (by simpa using hk)
      simpa using R.mul_pow_quarter_eq K A (n := 5) (by decide) ha (by simpa using hv)
  obtain ⟨hu, hu0, ha1, ha2, he⟩ := hs.self_of_nhds
  obtain ⟨s, hs0, e3, eF, eE⟩ := C.half_arctan_deriv R A hu hu0
  have e3 := e3 5
  simp only [Int.cast_ofNat] at e3
  refine ⟨⟨⟨⟨⟨Or.inl h4, Or.inr ha1⟩, Or.inl ha0, hc1⟩, Or.inl ⟨ha2, hq0⟩⟩,
    ⟨Or.inl h2, ⟨Or.inl ha0, hc1⟩, hs.mono fun v h => (C.arctan _ h.1 h.2.1).1⟩,
    hs.mono fun v h => C.toE _ _ (C.dom_half_arctan _ h.1 h.2.1)⟩,
    (eE.const_mul (2 * (q⁻¹ * (P.pow a (5 * 4⁻¹))⁻¹))).congr_deriv ?_⟩
  rw [he, e3]
  field_simp

theorem rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm.heads rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm .real :=
  ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticEHeadHasItsMeaning.real hE) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm.heads rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm .complex :=
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_01Rule006OneOverFractionalPowerOfQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE) (PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdE : EllipticEHeadHasItsMeaning I E DE)
    (A : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm.conditions rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm.body rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdE.val, rdE.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, ⟨⟨-, hc1⟩, hq0⟩, -⟩ := hcs
  have hq2 := R.sq _ hc1
  generalize I.root (-(b * a⁻¹)) 2 = q at *
  have ha0 := (R.pos _ ha).2
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  have h4 : (4 : 𝕜) ≠ 0 := by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hr : ∀ v, a + b * v ^ 2 = a * (1 - (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  simp only [hr] at hF ⊢
  obtain ⟨⟨-, hF⟩, -⟩ := hF
  have hs : ∀ᶠ v in 𝓝 t, I.rootDefined (1 - (q * v) ^ 2) 2 ∧ 1 - (q * v) ^ 2 ≠ 0 ∧
      P.powDefined a (4⁻¹) ∧ P.pow a (4⁻¹) ≠ 0 ∧
      P.pow (a * (1 - (q * v) ^ 2)) (4⁻¹) = P.pow a (4⁻¹) * P.pow (1 - (q * v) ^ 2) (4⁻¹) :=
    hF.mono fun v hv => by
      have hv := hv.resolve_left fun ⟨k, hk, _⟩ =>
        R.not_quarter 1 k (by decide) (by simpa using hk)
      simpa using R.mul_pow_quarter_eq K A (n := 1) (by decide) ha (by simpa using hv)
  obtain ⟨hu, hu0, ha1, ha2, he⟩ := hs.self_of_nhds
  obtain ⟨s, hs0, e3, eF, eE⟩ := C.half_arcsin_deriv R A hu hu0
  have e3 := e3 1
  simp only [Int.cast_one, one_mul] at e3
  refine ⟨⟨⟨⟨⟨Or.inl h4, Or.inr ha1⟩, Or.inl ha0, hc1⟩, Or.inl ⟨ha2, hq0⟩⟩,
    ⟨Or.inl h2, ⟨Or.inl ha0, hc1⟩, hs.mono fun v h => (C.arcsin _ h.1 h.2.1).1⟩,
    hs.mono fun v h => C.toE _ _ (C.dom_half_arcsin _ h.1 h.2.1)⟩,
    (eE.const_mul (2 * (q⁻¹ * (P.pow a (4⁻¹))⁻¹))).congr_deriv ?_⟩
  rw [he, e3]
  field_simp

theorem rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm.heads rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm .real :=
  ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticEHeadHasItsMeaning.real hE) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm.heads rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm .complex :=
  ⟨ellipticE_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_01Rule020OneOverFourthRootOfQuadraticBinomialClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticEHeadHasItsMeaning.complex hE) (PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdF : EllipticFHeadHasItsMeaning I F DF)
    (A : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm.conditions rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm.body rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdF.val, rdF.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, ⟨⟨-, hc1⟩, hq0⟩, -⟩ := hcs
  have hq2 := R.sq _ hc1
  generalize I.root (b * a⁻¹) 2 = q at *
  have ha0 := (R.pos _ ha).2
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  have h4 : (4 : 𝕜) ≠ 0 := by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hr : ∀ v, a + b * v ^ 2 = a * (1 + (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp
  simp only [hr] at hF ⊢
  obtain ⟨⟨-, hF⟩, -⟩ := hF
  have hs : ∀ᶠ v in 𝓝 t, I.rootDefined (1 + (q * v) ^ 2) 2 ∧ 1 + (q * v) ^ 2 ≠ 0 ∧
      P.powDefined a (3 * 4⁻¹) ∧ P.pow a (3 * 4⁻¹) ≠ 0 ∧
      P.pow (a * (1 + (q * v) ^ 2)) (3 * 4⁻¹) = P.pow a (3 * 4⁻¹) * P.pow (1 + (q * v) ^ 2) (3 * 4⁻¹) :=
    hF.mono fun v hv => by
      have hv := hv.resolve_left fun ⟨k, hk, _⟩ =>
        R.not_quarter 3 k (by decide) (by simpa using hk)
      simpa using R.mul_pow_quarter_eq K A (n := 3) (by decide) ha (by simpa using hv)
  obtain ⟨hu, hu0, ha1, ha2, he⟩ := hs.self_of_nhds
  obtain ⟨s, hs0, e3, eF, eE⟩ := C.half_arctan_deriv R A hu hu0
  have e3 := e3 3
  simp only [Int.cast_ofNat] at e3
  refine ⟨⟨⟨⟨⟨Or.inl h4, Or.inr ha1⟩, Or.inl ha0, hc1⟩, Or.inl ⟨ha2, hq0⟩⟩,
    ⟨Or.inl h2, ⟨Or.inl ha0, hc1⟩, hs.mono fun v h => (C.arctan _ h.1 h.2.1).1⟩,
    hs.mono fun v h => C.dom_half_arctan _ h.1 h.2.1⟩,
    (eF.const_mul (2 * (q⁻¹ * (P.pow a (3 * 4⁻¹))⁻¹))).congr_deriv ?_⟩
  rw [he, e3]
  field_simp

theorem rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm.heads rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm .real :=
  ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticFHeadHasItsMeaning.real hE) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm.heads rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm .complex :=
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_01Rule023OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE) (PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rdF : EllipticFHeadHasItsMeaning I F DF)
    (A : PowerAlgebraLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm.conditions rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm.body rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rdF.val, rdF.dom,
    K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, ⟨⟨-, hc1⟩, hq0⟩, -⟩ := hcs
  have hq2 := R.sq _ hc1
  generalize I.root (-(b * a⁻¹)) 2 = q at *
  have ha0 := (R.pos _ ha).2
  have h2 : (2 : 𝕜) ≠ 0 := R.two_ne
  have h4 : (4 : 𝕜) ≠ 0 := by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hr : ∀ v, a + b * v ^ 2 = a * (1 - (q * v) ^ 2) := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  simp only [hr] at hF ⊢
  obtain ⟨⟨-, hF⟩, -⟩ := hF
  have hs : ∀ᶠ v in 𝓝 t, I.rootDefined (1 - (q * v) ^ 2) 2 ∧ 1 - (q * v) ^ 2 ≠ 0 ∧
      P.powDefined a (3 * 4⁻¹) ∧ P.pow a (3 * 4⁻¹) ≠ 0 ∧
      P.pow (a * (1 - (q * v) ^ 2)) (3 * 4⁻¹) = P.pow a (3 * 4⁻¹) * P.pow (1 - (q * v) ^ 2) (3 * 4⁻¹) :=
    hF.mono fun v hv => by
      have hv := hv.resolve_left fun ⟨k, hk, _⟩ =>
        R.not_quarter 3 k (by decide) (by simpa using hk)
      simpa using R.mul_pow_quarter_eq K A (n := 3) (by decide) ha (by simpa using hv)
  obtain ⟨hu, hu0, ha1, ha2, he⟩ := hs.self_of_nhds
  obtain ⟨s, hs0, e3, eF, eE⟩ := C.half_arcsin_deriv R A hu hu0
  have e3 := e3 3
  simp only [Int.cast_ofNat] at e3
  refine ⟨⟨⟨⟨⟨Or.inl h4, Or.inr ha1⟩, Or.inl ha0, hc1⟩, Or.inl ⟨ha2, hq0⟩⟩,
    ⟨Or.inl h2, ⟨Or.inl ha0, hc1⟩, hs.mono fun v h => (C.arcsin _ h.1 h.2.1).1⟩,
    hs.mono fun v h => C.dom_half_arcsin _ h.1 h.2.1⟩,
    (eF.const_mul (2 * (q⁻¹ * (P.pow a (3 * 4⁻¹))⁻¹))).congr_deriv ?_⟩
  rw [he, e3]
  field_simp

theorem rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm.heads rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm .real :=
  ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E) (EllipticIntegralDerivativeLaws.real E)
    (EllipticFHeadHasItsMeaning.real hE) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm.heads rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm .complex :=
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_02_01Rule024OneOverQuadraticBinomialToThreeFourthsClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E) (EllipticIntegralDerivativeLaws.complex E)
    (EllipticFHeadHasItsMeaning.complex hE) (PowerAlgebraLaws.complex_with_heads E)⟩

end

end OSR.Rubi
