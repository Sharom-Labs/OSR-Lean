module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi1128r159` with the condition `b ≠ 0`. -/
def rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion with
    id := rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 0),
    .gt (.int 1) (.var "n"),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .nint (.var "m"),
    .nint (.var "n")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #159: splitting into two integrals. -/
theorem rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, ho2, ho3, ho4, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have ho34n := oc.ne _ _ (oc.trans _ _ _ ho3 ho4)
  have ho4n := oc.ne _ _ ho4
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi1128r161` with the condition `a ≠ 0`. -/
def rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion with
    id := rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .nint (.var "m"),
    .nint (.var "n")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #161: splitting into two integrals. -/
theorem rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, hl1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (e * t) (m + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real.off_all_cuts_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting.conditions rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting.body rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting.result rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = (k2 : 𝕜) + 1 / 2 := by linear_combination hi2
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination e * h)
  have hb1 : (e * x) ^ k2 = e ^ k2 * x ^ k2 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := e * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (e * x) 2 * (e ^ k2
      * x ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k1 H9 (by ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H9
      (by push_cast; ring) (by rw [hb2])
  have hz2 : e ^ (k2 + 1) = e ^ k2
      * e := zpow_eq_of_exponent_shift (n := k2) H1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := e ^ k2 * e) (k2 + 1) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 + 1) = x ^ k2
      * x := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := x ^ k2 * x) (k2 + 1) (hn1)
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn3 : I.root (e * x) 2 * I.root (c + d * x) 2 ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 = I.root (c + d * x) 2 * I.root (e
        * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero hr2 (L.pow.ne_zero _ _ H9))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  refine ⟨⟨⟨⟨hr1, hr2⟩, hn3⟩, ⟨hp4.1, hp5.1⟩, H10⟩, hp3.1, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H9))
  have hx2 : I.root (e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ hr2
  generalize I.root (e * x) 2 = X1 at *
  generalize e ^ k2 = X2 at *
  generalize x ^ k2 = X3 at *
  generalize I.root (c + d * x) 2 = X4 at *
  generalize (c + d * x) ^ k1 = X5 at *
  have hd_hs1 : x ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : e = X1 ^ 2 / x := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  obtain rfl : c = -(d * x) + X4 ^ 2 := by linear_combination -hs2
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : (-(d * x) + X4 ^ 2) + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting_holds_real : rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting_holds_complex : rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
