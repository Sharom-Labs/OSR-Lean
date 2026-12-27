module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.HalfPower
import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.3.3 #21: splitting into two integrals. -/
theorem rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule022BinomialOverBinomialExpansion.conditions
      rubi01_02_03_03Rule022BinomialOverBinomialExpansion.body rubi01_02_03_03Rule022BinomialOverBinomialExpansion.result
      rubi01_02_03_03Rule022BinomialOverBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule022BinomialOverBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd : (∀ᶠ x in 𝓝 t, P.powDefined x (2 * n)) ∧
      ∀ᶠ x in 𝓝 t, ¬a + c * P.pow x (2 * n) = 0 ∨ P.powDefined (a + c * P.pow x (2 * n)) (-1) := by
    rcases hcs with rfl | rfl
    · exact ⟨hbb, hbc⟩
    · exact ⟨hba.mono fun v hv =>
        (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hv hv (by push_cast; ring)).1,
        .of_forall fun v => .inl (by simpa using hbc0)⟩
  refine ⟨⟨hd, hba, hd⟩, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hs2 : P.pow t (2 * n) = P.pow t n ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  have hsq : c * P.pow t n2 = c * P.pow t n ^ 2 := by
    rcases hcs with he1 | hc0
    · rw [he1, hs2]
    · simp [hc0]
  rw [hsq] at hbc0 ⊢
  rw [hs2]
  clear hba hbb hbc h1 h2 hsq hs2 hcs hd
  generalize P.pow t n = W2 at *
  generalize hz3 : a + c * W2 ^ 2 = z3 at *
  field_simp

theorem rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_real : rubi01_02_03_03Rule022BinomialOverBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_complex : rubi01_02_03_03Rule022BinomialOverBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule021BinomialOverBinomialExpansion.conditions rubi01_02_03_03Rule021BinomialOverBinomialExpansion.body rubi01_02_03_03Rule021BinomialOverBinomialExpansion.result rubi01_02_03_03Rule021BinomialOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule021BinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨hc0, hq⟩, hq0⟩ := hc
  obtain ⟨hx, -, hF⟩ := hF
  rw [L.pow_two_mul hx] at hF ⊢
  have hs1 := L.root_sq _ hq
  have ha : a ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq0 (by rw [hs1]; ring)
  generalize P.pow x n = X at *
  generalize I.root (-1 * a * c⁻¹) 2 = q at *
  have hs2 : c * q ^ 2 = -a := by rw [hs1]; field_simp
  have hf : a * (a + c * X ^ 2) = (a + c * q * X) * (a + -1 * c * q * X) := by
    linear_combination c * X ^ 2 * hs2
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero ha hF)
  refine ⟨⟨⟨⟨⟨hc0, hq⟩, hx⟩, hf1⟩, ⟨⟨hc0, hq⟩, hx⟩, hf2⟩, ⟨⟨hc0, hq⟩, hc0, hq⟩, ?_⟩
  have hv : a + c * X ^ 2 = a⁻¹ * ((a + c * q * X) * (a + -1 * c * q * X)) := by
    rw [← hf]; field_simp
  rw [hv]
  clear hf hv hF hs1
  generalize e1 : a + c * q * X = D1 at *
  generalize e2 : a + -1 * c * q * X = D2 at *
  field_simp
  subst e1 e2
  linear_combination (-2 * e * X) * hs2

theorem rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_real : rubi01_02_03_03Rule021BinomialOverBinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_off_all_cuts : rubi01_02_03_03Rule021BinomialOverBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule018BinomialOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule018BinomialOverBinomialExpansion.conditions rubi01_02_03_03Rule018BinomialOverBinomialExpansion.body rubi01_02_03_03Rule018BinomialOverBinomialExpansion.result rubi01_02_03_03Rule018BinomialOverBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_03_03Rule018BinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain rfl : n2 = 2 * n := by tauto
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := L.pow_half_defined_and_pow_eq_sq H hx (by tauto)
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hT : a + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  generalize P.pow x (n * 2⁻¹) = X at *
  have h1 : I.rootDefined (-2 * d * e) 2 := by tauto
  have hl : a ≠ 0 := by tauto
  have ho : d ≠ 0 := by tauto
  have he : c * d ^ 2 + -1 * a * e ^ 2 = 0 := by tauto
  have hs1 := L.root_sq _ h1
  generalize I.root (-2 * d * e) 2 = r at *
  have hf : d ^ 2 * (a + c * (X ^ 2) ^ 2) = a * ((d + -1 * r * X + -1 * e * X ^ 2) * (d + r * X + -1 * e * X ^ 2)) := by
    linear_combination X ^ 4 * he + a * X ^ 2 * hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1
    (right_ne_zero_of_mul (hf ▸ mul_ne_zero (pow_ne_zero 2 ho) hT))
  have h2l := mul_ne_zero two_ne_zero hl
  refine ⟨by tauto, by tauto, ?_⟩
  have hv' : a + c * (X ^ 2) ^ 2 = a * ((d + -1 * r * X + -1 * e * X ^ 2) * (d + r * X + -1 * e * X ^ 2)) * (d ^ 2)⁻¹ := by
    rw [← hf]; field_simp
  rw [hv']
  clear hf hv' h1 he hT h2l
  clear hc hv hF
  generalize e1 : d + -1 * r * X + -1 * e * X ^ 2 = D1 at *
  generalize e2 : d + r * X + -1 * e * X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  linear_combination (-2 * X ^ 2) * hs1

theorem rubi01_02_03_03Rule018BinomialOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule018BinomialOverBinomialExpansion.heads rubi01_02_03_03Rule018BinomialOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule018BinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule018BinomialOverBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_03_03Rule018BinomialOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule018BinomialOverBinomialExpansion.heads rubi01_02_03_03Rule018BinomialOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule018BinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule018BinomialOverBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule019BinomialOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (N : InterpretationLawsNearPoint I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule019BinomialOverBinomialExpansion.conditions rubi01_02_03_03Rule019BinomialOverBinomialExpansion.body rubi01_02_03_03Rule019BinomialOverBinomialExpansion.result rubi01_02_03_03Rule019BinomialOverBinomialExpansion.integrals := by
  have L := N.toInterpretationLaws
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_03_03Rule019BinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain rfl : n2 = 2 * n := by tauto
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := L.pow_half_defined_and_pow_eq_sq H hx (by tauto)
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hT : a + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  generalize P.pow x (n * 2⁻¹) = X at *
  have h4 : ¬∃ n : ℤ, (4 : 𝕜)⁻¹ = n ∧ (n < 0 → ¬a * c⁻¹ = 0) :=
    InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by norm_num) (by norm_num)
  have hp : P.powDefined (a * c⁻¹) (4⁻¹) := hv.2.resolve_left h4
  have hc0 : c ≠ 0 := by tauto
  have h2 : I.rootDefined (2 : 𝕜) 2 := N.rootDefined_ofNat 2
  have hq0 := L.alg.ne_zero _ _ hp
  have hs0 := L.root_ne_zero h2 two_ne_zero
  have hs2 := L.root_sq _ h2
  have hq4 : P.pow (a * c⁻¹) (4⁻¹) ^ 4 = a * c⁻¹ := by
    have h := (L.alg.mul_int _ (4⁻¹) 4 hp).2
    rw [Int.cast_ofNat, inv_mul_cancel₀ (by norm_num), L.pow.pow_one] at h
    exact_mod_cast h.symm
  generalize P.pow (a * c⁻¹) (4⁻¹) = q at *
  generalize I.root (2 : 𝕜) 2 = s at *
  have hf : a + c * (X ^ 2) ^ 2 =
      c * ((q ^ 2 + -1 * s * q * X + X ^ 2) * (q ^ 2 + s * q * X + X ^ 2)) := by
    have h5 : a = c * q ^ 4 := by rw [hq4]; field_simp
    rw [h5]
    linear_combination c * q ^ 2 * X ^ 2 * hs2
  rw [hf] at hT ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hT)
  have hk : 2 * s * c * q ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hs0) hc0) (pow_ne_zero 3 hq0)
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hT hs2 hq4 hk h4 h2 hp
  clear hc hv hF
  generalize e1 : q ^ 2 + -1 * s * q * X + X ^ 2 = D1 at *
  generalize e2 : q ^ 2 + s * q * X + X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_03Rule019BinomialOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule019BinomialOverBinomialExpansion.heads rubi01_02_03_03Rule019BinomialOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule019BinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule019BinomialOverBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_03_03Rule019BinomialOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule019BinomialOverBinomialExpansion.heads rubi01_02_03_03Rule019BinomialOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule019BinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule019BinomialOverBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

open OSR.Calculus in
/-- `rubi01_02_03_03Rule019BinomialOverBinomialExpansion`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_03_03Rule019BinomialOverBinomialExpansionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_03_03Rule019BinomialOverBinomialExpansion.withConstantsOffCut with id := "integration.rubi01_02_03_03Rule019BinomialOverBinomialExpansionWithConstantsOffCut" }

/-- The heads of `rubi01_02_03_03Rule019BinomialOverBinomialExpansionWithConstantsOffCut`. -/
noncomputable def rubi01_02_03_03Rule019BinomialOverBinomialExpansionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_03_03Rule019BinomialOverBinomialExpansion.heads

theorem rubi01_02_03_03Rule019BinomialOverBinomialExpansionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_03_03Rule019BinomialOverBinomialExpansionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_03_03Rule019BinomialOverBinomialExpansionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_03_03Rule019BinomialOverBinomialExpansion.heads]) rubi01_02_03_03Rule019BinomialOverBinomialExpansion_holds_off_all_cuts

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (N : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.conditions rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.body rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.result rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.integrals := by
  have L := N.toInterpretationLaws
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  have h6 : ¬∃ n : ℤ, (6 : 𝕜)⁻¹ = n ∧ (n < 0 → ¬c * a⁻¹ = 0) :=
    InterpretationLaws.not_exists_int_and_of_not_dvd 1 6 (by norm_num) (by norm_num)
  have hp : P.powDefined (c * a⁻¹) (6⁻¹) := hv.2.resolve_left h6
  have ha : a ≠ 0 := by tauto
  have hT : a + c * x ^ 6 ≠ 0 := by tauto
  have h3 : I.rootDefined (3 : 𝕜) 2 := N.rootDefined_ofNat 3
  have hq0 := L.alg.ne_zero _ _ hp
  have ht := L.root_sq _ h3
  have hq6 : P.pow (c * a⁻¹) (6⁻¹) ^ 6 = c * a⁻¹ := by
    have h := (L.alg.mul_int _ (6⁻¹) 6 hp).2
    rw [Int.cast_ofNat, inv_mul_cancel₀ (by norm_num), L.pow.pow_one] at h
    exact_mod_cast h.symm
  generalize P.pow (c * a⁻¹) (6⁻¹) = q at *
  generalize I.root (3 : 𝕜) 2 = t at *
  have hf : a + c * x ^ 6 = a * ((1 + q ^ 2 * x ^ 2) * ((1 + -1 * t * q * x + q ^ 2 * x ^ 2) *
      (1 + t * q * x + q ^ 2 * x ^ 2))) := by
    have h5 : c = a * q ^ 6 := by rw [hq6]; field_simp
    rw [h5]
    linear_combination a * q ^ 2 * x ^ 2 * (1 + q ^ 2 * x ^ 2) * ht
  rw [hf] at hT ⊢
  obtain ⟨hf0, hf12⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hT)
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 hf12
  have hk1 : 3 * a * q ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero 2 hq0)
  have hk2 : 6 * a * q ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero 2 hq0)
  refine ⟨by tauto, by tauto, ?_⟩
  have hN : d + e * x ^ 3 = (6 * q ^ 2)⁻¹ * (2 * (q ^ 2 * d + -1 * e * x) *
      ((1 + -1 * t * q * x + q ^ 2 * x ^ 2) * (1 + t * q * x + q ^ 2 * x ^ 2)) +
      (1 + q ^ 2 * x ^ 2) * ((2 * q ^ 2 * d + -1 * (t * q ^ 3 * d + -1 * e) * x) *
        (1 + t * q * x + q ^ 2 * x ^ 2) + (2 * q ^ 2 * d + (t * q ^ 3 * d + e) * x) *
          (1 + -1 * t * q * x + q ^ 2 * x ^ 2))) := by
    rw [eq_inv_mul_iff_mul_eq₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0))]
    linear_combination (2 * q ^ 4 * d * x ^ 2 - 2 * e * q ^ 2 * x ^ 3 +
      2 * q ^ 4 * d * x ^ 2 * (1 + q ^ 2 * x ^ 2)) * ht
  rw [hN]
  clear hc hv hF hf hN hT hf12 hq6 ht h3 h6 hp hk1 hk2
  generalize 1 + q ^ 2 * x ^ 2 = D0 at *
  generalize 1 + -1 * t * q * x + q ^ 2 * x ^ 2 = D1 at *
  generalize 1 + t * q * x + q ^ 2 * x ^ 2 = D2 at *
  generalize q ^ 2 * d + -1 * e * x = N0 at *
  generalize 2 * q ^ 2 * d + -1 * (t * q ^ 3 * d + -1 * e) * x = N1 at *
  generalize 2 * q ^ 2 * d + (t * q ^ 3 * d + e) * x = N2 at *
  field_simp
  ring

theorem rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.heads rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.heads rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
