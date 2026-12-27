module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.RootsOfRealSum
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.3 #22: rewriting as the same integral. -/
theorem rubi05_01_03Rule030QuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule030QuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated.conditions
      rubi05_01_03Rule030QuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated.body rubi05_01_03Rule030QuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated.result
      rubi05_01_03Rule030QuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_01_03Rule030QuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi05_01_03Rule030QuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated_holds_real : rubi05_01_03Rule030QuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated.HoldsForAllExponents .real :=
  rubi05_01_03Rule030QuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_03Rule030QuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated_holds_complex : rubi05_01_03Rule030QuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_03Rule030QuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) (R : RootMulLawWhenSumIsReal I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.conditions rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.body rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.result rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "f" = f, env "g" = g, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨i, hi⟩, hni, ⟨j, hj⟩, hnj, -, hd, ⟨he, hg⟩, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨s, hs⟩ : ∃ s : ℤ, p = s + 2⁻¹ := by
    obtain ⟨s, rfl | rfl⟩ := i.even_or_odd'
    · exact absurd ⟨s, by push_cast at hi; linear_combination 2⁻¹ * hi⟩ hni
    · exact ⟨s, by push_cast at hi; linear_combination 2⁻¹ * hi⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, q = t + 2⁻¹ := by
    obtain ⟨t, rfl | rfl⟩ := j.even_or_odd'
    · exact absurd ⟨t, by push_cast at hj; linear_combination 2⁻¹ * hj⟩ hnj
    · exact ⟨t, by push_cast at hj; linear_combination 2⁻¹ * hj⟩
  have hw := L.lt_neg _ hg
  have hdd : I.lt 0 (d * d) := by rwa [← pow_two]
  have h4 : f + g * x = -(g * e⁻¹) * (d + -(e * x)) := by
    field_simp
    linear_combination hq1
  have h5 : d * d * (1 + -1 * c ^ 2 * x ^ 2) = (d + e * x) * (d + -(e * x)) := by
    linear_combination -x ^ 2 * hq2
  rw [h4] at h2 ⊢
  obtain ⟨h6, h7, h8⟩ := L.scale _ _ q (.inr hw) h2
  have h9 := (L.shift (e := q) 1 (t - s) h1 rfl
    (by push_cast; linear_combination ht - hs) rfl).1
  obtain ⟨h11, h12⟩ := R.mul_pow_of_real_sum L.toInterpretationLaws t ht (.inl (by
    rw [show (d + e * x + (d + -(e * x))) ^ 2 = 2 ^ 2 * d ^ 2 by ring]
    exact L.lt_mul _ _ (by rw [pow_two]; exact L.lt_mul _ _ (L.lt_ofNat 2) (L.lt_ofNat 2)) hd)) h9 h7
  rw [← h5] at h11 h12
  obtain ⟨h13, h14, h15⟩ := L.scale _ _ q (.inr hdd) h11
  have hw0 := (L.root_of_pos _ hw).2
  have h16 := L.scale_mul _ _ q (.inr hw) hw0 h13
  have h17 := (L.scale _ _ q (.inr hw) h16).2.2
  have p1 := L.pow_eq_of_two_exponent_integer_shift (e := p + -1 * q) 1 (-1) 0 h1 h9 rfl (by push_cast; ring) rfl
  have h18 := L.pow_ne h9
  rw [h15] at h12
  rw [show -1 * d ^ 2 * g * e⁻¹ = -(g * e⁻¹) * (d * d) by ring, h17, h8, p1.2]
  refine ⟨⟨⟨p1.1, h14⟩, h3⟩, ⟨he, h16⟩, ?_⟩
  rw [zpow_one, zpow_neg_one, zpow_zero, mul_one]
  generalize P.pow (a + b * I.fn .arcsin (c * x)) n = X1 at *
  generalize P.pow (d + e * x) q = X2 at *
  generalize P.pow (d + e * x) p = X3 at *
  generalize P.pow (d + -(e * x)) q = X4 at *
  generalize P.pow (-(g * e⁻¹)) q = X5 at *
  generalize P.pow (d * d) q = X6 at *
  generalize P.pow (1 + -1 * c ^ 2 * x ^ 2) q = X7 at *
  field_simp
  linear_combination X5 * X3 * X1 * h12

theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_real : rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .real := rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_of_laws InterpretationLawsNearPoint.real RootMulLawWhenSumIsReal.real

theorem rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_complex : rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_01_03Rule031TwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_of_laws InterpretationLawsNearPoint.complex RootMulLawWhenSumIsReal.complex

theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) (R : RootMulLawWhenSumIsReal I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting.conditions rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting.body rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting.result rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "f" = f, env "g" = g, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨i, hi⟩, hni, ⟨j, hj⟩, hnj, -, hd, ⟨he, hg⟩, -⟩ := hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨s, hs⟩ : ∃ s : ℤ, p = s + 2⁻¹ := by
    obtain ⟨s, rfl | rfl⟩ := i.even_or_odd'
    · exact absurd ⟨s, by push_cast at hi; linear_combination 2⁻¹ * hi⟩ hni
    · exact ⟨s, by push_cast at hi; linear_combination 2⁻¹ * hi⟩
  obtain ⟨t, ht⟩ : ∃ t : ℤ, q = t + 2⁻¹ := by
    obtain ⟨t, rfl | rfl⟩ := j.even_or_odd'
    · exact absurd ⟨t, by push_cast at hj; linear_combination 2⁻¹ * hj⟩ hnj
    · exact ⟨t, by push_cast at hj; linear_combination 2⁻¹ * hj⟩
  have hw := L.lt_neg _ hg
  have hdd : I.lt 0 (d * d) := by rwa [← pow_two]
  have h4 : f + g * x = -(g * e⁻¹) * (d + -(e * x)) := by
    field_simp
    linear_combination hq1
  have h5 : d * d * (1 + -1 * c ^ 2 * x ^ 2) = (d + e * x) * (d + -(e * x)) := by
    linear_combination -x ^ 2 * hq2
  rw [h4] at h2 ⊢
  obtain ⟨h6, h7, h8⟩ := L.scale _ _ q (.inr hw) h2
  have h9 := (L.shift (e := q) 1 (t - s) h1 rfl
    (by push_cast; linear_combination ht - hs) rfl).1
  obtain ⟨h11, h12⟩ := R.mul_pow_of_real_sum L.toInterpretationLaws t ht (.inl (by
    rw [show (d + e * x + (d + -(e * x))) ^ 2 = 2 ^ 2 * d ^ 2 by ring]
    exact L.lt_mul _ _ (by rw [pow_two]; exact L.lt_mul _ _ (L.lt_ofNat 2) (L.lt_ofNat 2)) hd)) h9 h7
  rw [← h5] at h11 h12
  obtain ⟨h13, h14, h15⟩ := L.scale _ _ q (.inr hdd) h11
  have hw0 := (L.root_of_pos _ hw).2
  have h16 := L.scale_mul _ _ q (.inr hw) hw0 h13
  have h17 := (L.scale _ _ q (.inr hw) h16).2.2
  have p1 := L.pow_eq_of_two_exponent_integer_shift (e := p + -1 * q) 1 (-1) 0 h1 h9 rfl (by push_cast; ring) rfl
  have h18 := L.pow_ne h9
  rw [h15] at h12
  rw [show -1 * d ^ 2 * g * e⁻¹ = -(g * e⁻¹) * (d * d) by ring, h17, h8, p1.2]
  refine ⟨⟨⟨p1.1, h14⟩, h3⟩, ⟨he, h16⟩, ?_⟩
  rw [zpow_one, zpow_neg_one, zpow_zero, mul_one]
  generalize P.pow (a + b * I.fn .arccos (c * x)) n = X1 at *
  generalize P.pow (d + e * x) q = X2 at *
  generalize P.pow (d + e * x) p = X3 at *
  generalize P.pow (d + -(e * x)) q = X4 at *
  generalize P.pow (-(g * e⁻¹)) q = X5 at *
  generalize P.pow (d * d) q = X6 at *
  generalize P.pow (1 + -1 * c ^ 2 * x ^ 2) q = X7 at *
  field_simp
  linear_combination X5 * X3 * X1 * h12

theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_real : rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .real := rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_of_laws InterpretationLawsNearPoint.real RootMulLawWhenSumIsReal.real

theorem rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_complex : rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_01_03Rule032TwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_of_laws InterpretationLawsNearPoint.complex RootMulLawWhenSumIsReal.complex

end

end OSR.Rubi
