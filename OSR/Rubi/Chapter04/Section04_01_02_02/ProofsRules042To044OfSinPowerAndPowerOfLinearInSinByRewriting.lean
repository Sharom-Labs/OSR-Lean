module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules032To047WithPowersOfCosAndLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #42: raising `m` by 1. -/
theorem rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.conditions
      rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.result
      rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have he1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W2 at *
  generalize P.pow (d * I.sin (e + f * t)) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule042CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b, env "m" = m at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a + -1 * b * I.sin (e + f * x) = a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (rfl)
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H6 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : g ^ (-(2 * k1)) = ((g ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-2) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a * g⁻¹) (e := 2 * (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * ((g ^ k1) ^ 2)⁻¹)
      (2 * k1) (mul_ne_zero (H6) (inv_ne_zero (H1)))
      (by push_cast; ring) (by
      rw [show a * g⁻¹ = a * g ^ (-1 : ℤ) by
          (field_simp <;> ring), mul_zpow, ← zpow_mul g, show (-1 : ℤ) *
            (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination g * h)
  have hz3 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : g ^ (2 * k1) = (g ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (g * I.cos (e + f * x)) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2 := by
    rw [show g * I.cos (e + f * x) = I.cos (e + f * x) * g by ring, mul_zpow, hz3, hz4]
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := 2 * (k1 : 𝕜) + p) (r := P.pow (g * I.cos
      (e + f * x)) p * ((I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2)) 1 (2 * k1) H8 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn2 : a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ ≠ 0 := by
    rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = (a ^ 2 * I.cos
        (e + f * x) ^ 2) / ((a + b * I.sin (e + f * x))) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ H6) (pow_ne_zero _ hn1)) ((L.pow.ne_zero _ _ H10))
  have hz5 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹) (e :=
      (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * (I.cos (e + f * x) ^ k1) ^ 2 * ((a + b * I.sin
      (e + f * x)) ^ k1)⁻¹) k1 (hn2)
      (by push_cast; ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos
          (e + f * x) ^ (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (I.cos (e + f * x)), ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz3, hz5])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨hp3.1, H9⟩, hp4.1, mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H6)))
      (pow_ne_zero _ ((zpow_ne_zero k1 hn1)))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H10))))⟩, ⟨H1, hp2.1⟩, ?_⟩
  have hx2 : (a + b * I.sin (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx5 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize (a + b * X2) ^ k1 = X5 at *
  generalize a ^ k1 = X6 at *
  generalize g ^ k1 = X7 at *
  generalize X1 ^ k1 = X8 at *
  field_simp <;> ring

theorem rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule043CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.conditions rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.body rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.result rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "d" = d, env "n" = n,
      env "a" = a, env "b" = b, env "m" = m at *
  have hw0 : a + b * I.sin (e + f * x) ≠ 0 := L.pow.ne_zero _ _ (by
      tauto : P.powDefined (a + b * I.sin (e + f * x)) m)
  have key0 : a + -1 * b * I.sin (e + f * x) = a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin
      (e + f * x))⁻¹ := by
    have h₂ : a ^ 2 + -1 * b ^ 2 = 0 := by tauto
    refine Eq.trans ?_ (div_eq_mul_inv _ _)
    rw [eq_div_iff hw0]
    linear_combination I.sin (e + f * x) ^ 2 * h₂ - a ^ 2 * L.fn.sq (e + f * x)
  simp only [key0] at hF ⊢
  obtain ⟨hq1, ⟨k1, rfl⟩, -, -, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (rfl)
  have hz1 : a ^ (2 * k1) = (a ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H6 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz2 : g ^ (-(2 * k1)) = ((g ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-2) 0 (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a * g⁻¹) (e := 2 * (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * ((g ^ k1) ^ 2)⁻¹)
      (2 * k1) (mul_ne_zero (H6) (inv_ne_zero (H1)))
      (by push_cast; ring) (by
      rw [show a * g⁻¹ = a * g ^ (-1 : ℤ) by
          (field_simp <;> ring), mul_zpow, ← zpow_mul g, show (-1 : ℤ) *
            (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hn1 : I.cos (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination g * h)
  have hz3 : I.cos (e + f * x) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n :=
      k1) hn1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hz4 : g ^ (2 * k1) = (g ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H1 2 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (g * I.cos (e + f * x)) ^ (2 * k1) = (I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2 := by
    rw [show g * I.cos (e + f * x) = I.cos (e + f * x) * g by ring, mul_zpow, hz3, hz4]
  have hp3 := L.shift (v := g * I.cos (e + f * x)) (e := 2 * (k1 : 𝕜) + p) (r := P.pow (g * I.cos
      (e + f * x)) p * ((I.cos (e + f * x) ^ k1) ^ 2 * (g ^ k1) ^ 2)) 1 (2 * k1) H9 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn2 : a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ ≠ 0 := by
    rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = (a ^ 2 * I.cos
        (e + f * x) ^ 2) / ((a + b * I.sin (e + f * x))) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ H6) (pow_ne_zero _ hn1)) ((L.pow.ne_zero _ _ H11))
  have hz5 : (a + b * I.sin (e + f * x)) ^ (-k1) = ((a + b * I.sin (e + f * x)) ^ k1)⁻¹ :=
      zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹) (e :=
      (k1 : 𝕜)) (r := (a ^ k1) ^ 2 * (I.cos (e + f * x) ^ k1) ^ 2 * ((a + b * I.sin
      (e + f * x)) ^ k1)⁻¹) k1 (hn2)
      (by push_cast; ring) (by
      rw [show a ^ 2 * I.cos (e + f * x) ^ 2 * (a + b * I.sin (e + f * x))⁻¹ = a ^ (2 : ℤ) * I.cos
          (e + f * x) ^ (2 : ℤ) * (a + b * I.sin (e + f * x)) ^ (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
            (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, mul_zpow, ← zpow_mul a,
            ← zpow_mul (I.cos (e + f * x)), ← zpow_mul (a + b * I.sin (e + f * x)), show
            (2 : ℤ) * k1 = 2 * k1 by ring, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz3, hz5])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨hp3.1, H10⟩, hp4.1, mul_ne_zero (mul_ne_zero (pow_ne_zero _ ((zpow_ne_zero k1 H6)))
      (pow_ne_zero _ ((zpow_ne_zero k1 hn1)))) (inv_ne_zero ((zpow_ne_zero k1
      (L.pow.ne_zero _ _ H11))))⟩, ⟨H1, hp2.1⟩, ?_⟩
  have hx2 : (a + b * I.sin (e + f * x)) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))
  have hx3 : a ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  have hx4 : I.cos (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx5 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (d * X2) n = X4 at *
  generalize (a + b * X2) ^ k1 = X5 at *
  generalize a ^ k1 = X6 at *
  generalize g ^ k1 = X7 at *
  generalize X1 ^ k1 = X8 at *
  field_simp <;> ring

theorem rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_real : rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .real := rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_complex : rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule044CosPowerTimesSinPowerTimesPowerOfLinearInSinRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
