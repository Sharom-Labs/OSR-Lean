module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi1128r130` with the conditions `b ≠ 0` and `c ≠ 0`. -/
def rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "n") (.var "p")) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.var "m"))] ++ [.ne (.var "b") (.int 0), .ne
      (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #130: raising `m` by 1. -/
theorem rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hl1, -, hn1, hn2⟩ := hcs
  have hv2 : p = -n := by linear_combination he2
  subst hv2
  clear he2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (-n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (-n + 1) = P.pow (a + b * t ^ 2) (-n) * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (-n + 1) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) (-n) = W3 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e * t) m = W6 at *
  generalize hz1 : c + d * t = z1 at *
  have hbb_e : e ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_t : t ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hz3 : a + b * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi1128r129` with the condition `a ≠ 0`. -/
def rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "n") (.var "p")) (.int 0),
    .gt (.int (-1)) (.var "p"),
    .rat (.var "m")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #129: lowering `n` by 1 and raising `p` by 1. -/
theorem rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hl1, -, hn1⟩ := hcs
  have hv2 : p = -n := by linear_combination he2
  subst hv2
  clear he2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (-n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬(-n) + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (-n + 1) = P.pow (a + b * t ^ 2) (-n) * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (-n + 1) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) (-n) = W3 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e * t) m = W6 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  generalize hw1 : (-n) + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b, env "p" = p at *
  obtain ⟨hq1, hq2, Ho1, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H3
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : n = -p := by linear_combination hq2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := (-p) + -1 * 1) (r := P.pow (c + d * x) (-p) * (c + d
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p * (-(b * c ^ 2) / d ^ 2 + b * x ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e * x) (e := m + -1) (r := P.pow (e * x) m * (e * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := (-p) + -1 * 1 + -1) (r := P.pow (c + d * x) (-p)
      * ((c + d * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (-(b
      * c ^ 2) / d ^ 2 + b * x ^ 2) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H6) (hn2)
  refine ⟨⟨⟨hp6.1, hp1.1⟩, hp2.1⟩, ⟨⟨⟨⟨H7, hp1.1⟩, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn5 : p + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (c + d * x) (-p) = X2 at *
  generalize P.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule063XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule064XPowerTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule066LinearPowerTimesXPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real
