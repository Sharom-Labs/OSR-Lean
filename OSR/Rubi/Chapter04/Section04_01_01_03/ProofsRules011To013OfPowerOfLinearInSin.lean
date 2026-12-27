module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedRules001To028
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_03Rule001TanPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_01_03Rule024TanPowerOverLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_01_03Rule023TanPowerOverLinearInSinExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.3 #12: splitting into two integrals. -/
theorem rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion.conditions rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion.body
      rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion.result rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬b = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  have hE1 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 3 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 3)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  have hE2 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 4 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 4)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_two _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hz1
    clear hg1 hg2 hg3 hb10 hb30 hl1 tri hc0 hs0
    grind
  · field_simp
    subst hz1
    clear hg1 hg2 hg3 hb10 hb30 hl1 tri hc0 hs0
    grind

theorem rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion_holds_real : rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion_holds_complex : rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule012PowerOfLinearInSinOverTanFourthPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- #11: at `a = b = e = 1`, `f = 0` the integrand is a constant, but the result divides by `f`. -/
theorem rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction_not_holds_real :
    ¬rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "f" then 0 else if s = "m" then 2⁻¹ else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env]
    exact ⟨⟨0, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, by norm_num⟩
  have ht1 : Real.tan 1 ≠ 0 := (Real.tan_pos_of_pos_of_lt_pi_div_two one_pos
    (by linarith [Real.pi_gt_three])).ne'
  have hF : ∀ᶠ v in 𝓝 (0 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.body := by
    simp [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, env,
      Function.update]
    exact ⟨Or.inl (by linarith), ⟨hc1.ne', Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.integrals, i.2 = J := by simp
    [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalWithPowers FieldInterpretation.real PowerExtension.real
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℝ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.real, FieldInterpretation.real, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq_some_iff _ _).1 hn).symm
  omega

/-- The same constants over `ℂ`. -/
theorem rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction_not_holds_complex :
    ¬rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "f" then 0 else if s = "m" then 2⁻¹ else 1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc1 : 0 < Real.cos 1 := Real.cos_one_pos
  have hcs : ∀ c ∈ rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env]
    exact ⟨⟨0, (intValue?_eq_some_iff _ _).2 (by norm_num [Complex.cpow_neg_one])⟩, by norm_num⟩
  have hc2 : Complex.cos 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos]; exact_mod_cast hc1.ne'
  have hs2 : Complex.sin 1 ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin]; exact_mod_cast hs1.ne'
  have ht1 : Complex.tan 1 ≠ 0 := by
    rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero hs2 hc2
  have hb : (1 : ℂ) + Complex.sin 1 ∈ Complex.slitPlane := by
    have : (1 : ℂ) + Complex.sin 1 = ((1 + Real.sin 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [this]; exact Complex.ofReal_mem_slitPlane.2 (by linarith)
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.body := by
    simp [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
    exact ⟨Or.inl hb, ⟨hc2, Or.inr (Or.inr ⟨ht1, 2, by norm_num⟩)⟩, Or.inr
      (Or.inr ⟨ht1, -1, by norm_num⟩)⟩
  obtain ⟨J, hJ⟩ : ∃ J, ∀ i ∈ rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.integrals, i.2 = J := by simp
    [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction]
  have hG := ((h env hcs 0 hF).2 (fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex
    (Function.update env "x" 0) J * v)
    (fun i hi => by
      rw [hJ i hi]
      exact ((hasDerivAt_id' (0 : ℂ)).const_mul _).congr_deriv (mul_one _))).1.self_of_nhds
  simp [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update] at hG
  obtain ⟨-, -, n, hn, h0⟩ := hG
  have hn : n = -1 := by exact_mod_cast ((intValue?_eq_some_iff _ _).1 hn).symm
  omega

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction` where the denominators of the result are not zero. -/
def rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate : CalculusRule := {rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction with
  id := rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.id ++ "Nondegenerate"
  conditions := rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction.conditions ++ [.ne (.var "f") (.int 0)]}

theorem rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate.conditions rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate.body
        rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate.result rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate, rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hq1, ⟨k1, hi1⟩, -, H1⟩ := hc
  obtain rfl : m = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  have hw1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ hF.1) (by
      rw [h, (pow_eq_zero_iff two_ne_zero).1 (show b ^ 2 = 0 by linear_combination a * h - hq1)];
        ring)
  obtain ⟨H2, H3, H4⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H2 (by push_cast; ring)
  have hb1 : (a + b * I.sin (e + f * x)) ^ k1 = (a + b * I.sin (e + f * x)) ^ k1 := rfl
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) ^ k1) k1 H2
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz1 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) 1 (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2 + -1) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 * (a + b * I.sin
      (e + f * x))⁻¹)) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => H4 (by linear_combination I.tan (e + f * x) * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn4 : f * I.tan (e + f * x) ≠ 0 := by
    rw [show f * I.tan (e + f * x) = f * I.tan (e + f * x) by ring]
    exact mul_ne_zero (H1) (hn1)
  refine ⟨⟨hp1.1, hn2⟩, ⟨⟨⟨hp1.1, H3, hn4⟩, hw1⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H3 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-((a + b * I.sin (e + f * x)) ^ k1 * I.root (a + b * I.sin
      (e + f * x)) 2 * (2 * (k1 : 𝕜) + 1) * (a * I.sin (e + f * x) - b))) / (2 * a * I.sin
      (e + f * x) * I.tan (e + f * x))) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-((a + b * I.sin (e + f * x)) ^ k1 * b * I.root (a + b * I.sin
      (e + f * x)) 2 * (2 * (k1 : 𝕜) + 1))) / (2 * I.cos (e + f * x) * I.tan (e + f * x) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-((a + b * I.sin (e + f * x)) ^ k1 * I.sin (e + f * x) * I.root
      (a + b * I.sin (e + f * x)) 2 * (2 * (k1 : 𝕜) + 1))) / (2 * a * I.cos (e + f * x) * I.tan
      (e + f * x) * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H3)
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize (a + b * X1) ^ k1 = X3 at *
  generalize I.tan (e + f * x) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_real : rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_complex : rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_01_01_03Rule011PowerOfLinearInSinOverTanSquaredReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 4.1.1.3 #13: splitting into two integrals. -/
theorem rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion.conditions rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion.body
      rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion.result rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3.self_of_nhds
  have hE1 : ∀ᶠ x in 𝓝 t, ¬(I.sin (e + f * x)) ^ 4 = 0 ∨ P.powDefined ((I.sin (e + f * x)) ^ 4)
    (-1) := by
    filter_upwards [hb1, hb3] with x hb1' hb3'
    left
    have hb1'' := K.ne_zero _ _ hb1'
    have hb3'' := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb3'
    simp only [tri.1, tri.2.1, tri.2.2.1] at *
    grind
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  have hs := hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  refine (h1.add h2).congr_deriv ?_
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hb10 hb30 tri hc0 hs0
  grind

theorem rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion_holds_real : rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion.HoldsForAllExponents .real :=
  rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion_holds_complex : rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_03Rule013PowerOfLinearInSinOverTanFourthPowerExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients

end

end OSR.Rubi
