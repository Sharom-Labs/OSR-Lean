module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedRules017To031WithPowersOfCosAndLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4122r18` with the condition `f ≠ 0`. -/
def rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction with
    id := rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.2 #18: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate.body
        rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate.result
      rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate, rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, ho1, hl1, hn1, hi1, hi2, hi3, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.sin (e + f * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = P.pow (a + b * I.sin (e + f * t)) m /
    (a + b * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * I.sin (e + f * t)) (n + 1) = P.pow (c + d * I.sin (e + f * t)) n *
    (c + d * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.sin (e + f * t)) (m + (-1)) = W1 at *
  generalize P.pow (c + d * I.sin (e + f * t)) (n + 1) = W2 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W5 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W6 at *
  have hsc6 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hz3 : c + d * sn1 = z3 at *
  generalize hw1 : 2 * n + p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction.conditions rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction.body rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction.result rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : m = -n - p + (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1) (r := P.pow (g * I.cos
      (e + f * x)) p * (g * I.cos (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := g * I.cos (e + f * x)) (e := p + 1 + -1) (r := P.pow (g * I.cos
      (e + f * x)) p) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := -n - p + (k1 : 𝕜) - 1 + -1) (r :=
      P.pow (a + b * I.sin (e + f * x)) (-n - p + (k1 : 𝕜) - 1) * (a + b * I.sin (e + f * x))⁻¹) 1
      (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H13 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := -n - p + (k1 : 𝕜) - 1 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) (-n - p + (k1 : 𝕜) - 1) * (a + b * I.sin (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨H11, hp5.1⟩, H13⟩, ⟨⟨⟨⟨hp1.1, H12⟩, H13⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (H5)
      (H3)) (H2)) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) (-n - p + (k1 : 𝕜) - 1) * P.pow (g * I.cos (e + f * x)) p * b ^ 2 *
      (2 * a * n + a * p - a * (k1 : 𝕜) + a - b * p * I.sin (e + f * x) + b * I.sin (e + f * x) *
      (k1 : 𝕜) - b * I.sin (e + f * x))) / (a * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) * (2 * n + p - 2 * (k1 : 𝕜) + 1))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * P.pow (a + b * I.sin
      (e + f * x)) (-n - p + (k1 : 𝕜) - 1) * P.pow (g * I.cos (e + f * x)) p *
      (2 * a * n + a * p - a * (k1 : 𝕜) + a - b * p * I.sin (e + f * x) + b * I.sin (e + f * x) *
      (k1 : 𝕜) - b * I.sin (e + f * x)))) / (a * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)) * (2 * n + p - 2 * (k1 : 𝕜) + 1))) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn1 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X2 at *; field_simp <;> ring), h, zero_mul])
  have hn2 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show 2 * n + p - 2 * (k1 : 𝕜) + 1 = -1 * (2 * (-n - p + (k1 : 𝕜) - 1) + p + 1) by ring]
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (-(a * d) / b + d * X2) n = X4 at *
  generalize P.pow (a + b * X2) (-n - p + (k1 : 𝕜) - 1) = X5 at *
  generalize eD1 : a + b * X2 = D1 at *
  generalize eD2 : -(a * d) / b + d * X2 = D2 at *
  generalize eD3 : 2 * (-n - p + (k1 : 𝕜) - 1) + p + 1 = D3 at *
  generalize eD4 : a - b * X2 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_02Rule017CosPowerTimesTwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction, rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReduction, rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_02Rule018CosPowerTimesTwoPowersOfLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real
