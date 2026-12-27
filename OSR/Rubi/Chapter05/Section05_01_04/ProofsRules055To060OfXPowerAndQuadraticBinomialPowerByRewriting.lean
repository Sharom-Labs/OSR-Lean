module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules039To060OfXPowerOverSqrtQuadraticBinomialAndGeneralForms
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.RootsOfRealSum
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.4 #47: rewriting as another integral. -/
theorem rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.conditions
      rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.body rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.result
      rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hi2, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbcn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2)) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_real : rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .real :=
  rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_complex : rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_04Rule055XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.4 #48: rewriting as another integral. -/
theorem rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.conditions
      rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.body rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.result
      rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hi2, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbcn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c * x) ^ 2))
    (hbc.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c * x) ^ 2)) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c * x) ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c * x) ^ 2)) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W1 at *
  generalize I.root (1 + (-(c * t) ^ 2)) 2 = z1 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  generalize hw1 : c ^ 2 * d + e = w1 at *
  field_simp

theorem rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_real : rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .real :=
  rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_complex : rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_04Rule056XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.4 #49: rewriting as the same integral. -/
theorem rubi05_01_04Rule057XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule057XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.conditions
      rubi05_01_04Rule057XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.body rubi05_01_04Rule057XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.result
      rubi05_01_04Rule057XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_01_04Rule057XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi05_01_04Rule057XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_real : rubi05_01_04Rule057XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .real :=
  rubi05_01_04Rule057XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_04Rule057XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_complex : rubi05_01_04Rule057XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_04Rule057XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.4 #50: rewriting as the same integral. -/
theorem rubi05_01_04Rule058XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule058XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated.conditions
      rubi05_01_04Rule058XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated.body rubi05_01_04Rule058XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated.result
      rubi05_01_04Rule058XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_01_04Rule058XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi05_01_04Rule058XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated_holds_real : rubi05_01_04Rule058XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated.HoldsForAllExponents .real :=
  rubi05_01_04Rule058XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_04Rule058XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated_holds_complex : rubi05_01_04Rule058XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_04Rule058XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) (R : RootMulLawWhenSumIsReal I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting.conditions rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting.body rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting.result rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "h" = h₀, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "f" = f,
      env "g" = g, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨i, hi⟩, hni, ⟨j, hj⟩, hnj, -, hd, ⟨he, hg⟩, -⟩ := hc
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hF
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
  refine ⟨⟨⟨⟨h0, p1.1⟩, h14⟩, h3⟩, ⟨he, h16⟩, ?_⟩
  rw [zpow_one, zpow_neg_one, zpow_zero, mul_one]
  generalize P.pow (a + b * I.fn .arcsin (c * x)) n = X1 at *
  generalize P.pow (d + e * x) q = X2 at *
  generalize P.pow (d + e * x) p = X3 at *
  generalize P.pow (d + -(e * x)) q = X4 at *
  generalize P.pow (-(g * e⁻¹)) q = X5 at *
  generalize P.pow (d * d) q = X6 at *
  generalize P.pow (1 + -1 * c ^ 2 * x ^ 2) q = X7 at *
  field_simp
  linear_combination P.pow (h₀ * x) m * X5 * X3 * X1 * h12

theorem rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_real : rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .real := rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_of_laws InterpretationLawsNearPoint.real RootMulLawWhenSumIsReal.real

theorem rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_complex : rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_01_04Rule059XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinRewriting_holds_of_laws InterpretationLawsNearPoint.complex RootMulLawWhenSumIsReal.complex

theorem rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) (R : RootMulLawWhenSumIsReal I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting.conditions rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting.body rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting.result rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "h" = h₀, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "f" = f,
      env "g" = g, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨i, hi⟩, hni, ⟨j, hj⟩, hnj, -, hd, ⟨he, hg⟩, -⟩ := hc
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hF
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
  refine ⟨⟨⟨⟨h0, p1.1⟩, h14⟩, h3⟩, ⟨he, h16⟩, ?_⟩
  rw [zpow_one, zpow_neg_one, zpow_zero, mul_one]
  generalize P.pow (a + b * I.fn .arccos (c * x)) n = X1 at *
  generalize P.pow (d + e * x) q = X2 at *
  generalize P.pow (d + e * x) p = X3 at *
  generalize P.pow (d + -(e * x)) q = X4 at *
  generalize P.pow (-(g * e⁻¹)) q = X5 at *
  generalize P.pow (d * d) q = X6 at *
  generalize P.pow (1 + -1 * c ^ 2 * x ^ 2) q = X7 at *
  field_simp
  linear_combination P.pow (h₀ * x) m * X5 * X3 * X1 * h12

theorem rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_real : rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .real := rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_of_laws InterpretationLawsNearPoint.real RootMulLawWhenSumIsReal.real

theorem rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_complex : rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_01_04Rule060XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccosRewriting_holds_of_laws InterpretationLawsNearPoint.complex RootMulLawWhenSumIsReal.complex

end

end OSR.Rubi
