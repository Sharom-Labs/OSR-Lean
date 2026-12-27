module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LinearPowerRuleCopies
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `r1114c13` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionCopy with
    id := "integration.rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate"
    conditions := rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionCopy.conditions ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #13: lowering `m` by 1. -/
theorem rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate.conditions
      rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate.body
        rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate.result
      rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, hn1, hi1, hi2, hi3, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : m + n + p + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_off_all_cuts : rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `r1114c12` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "m") (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
    .int (.var "m")] ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #12: lowering `m` by 1. -/
theorem rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.conditions
      rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.body
        rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.result
      rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, hn1, hi1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : m + n + p + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_off_all_cuts : rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_01_01_04Rule012ThreeLinearPowersTimesLinearReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReduction_holds_complex : rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionCopy]) (by simp)
    rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReduction_holds_real : rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReduction, rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionCopy]) (by simp)
    rubi01_01_01_04Rule013ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real.off_all_cuts_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule := {rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction with
  id := rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0), .ne (.app2 .add
      (.app2 .mul (.var "a") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.var "e"))) (.int 0)]}

theorem rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate.conditions rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate.body
        rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate.result rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, ⟨k1, hi1⟩, Ho1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : m = -n - p + (k1 : 𝕜) - 2 := by linear_combination hi1
  obtain ⟨⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2) * (a + b * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * x) (e := -n - p + (k1 : 𝕜) - 2 + 1 + -1) (r := P.pow (a + b
      * x) (-n - p + (k1 : 𝕜) - 2)) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * d - b * c ≠ 0 := fun h => H9 (by linear_combination h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H10 (by linear_combination h)
  have hn3 : n + p - (k1 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn4 : (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show (-n - p + (k1 : 𝕜) - 2 + 1) * (b * c + -1 * a * d) * (b * e + -1 * a * f) = (-1)
        * (a * d - b * c) * (a * f - b * e) * (n + p - (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (hn3)
  refine ⟨⟨⟨hp1.1, H12⟩, H13⟩, ⟨⟨⟨⟨hp1.1, hp2.1⟩, hp3.1⟩, hn4⟩, hn4⟩, ?_⟩
  have hn5 : -n - p + (k1 : 𝕜) - 2 + 1 ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn6 : b * c + -1 * a * d ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn7 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p + (k1 : 𝕜) - 2) = X3 at *
  generalize eD1 : -n - p + (k1 : 𝕜) - 2 + 1 = D1 at *
  generalize eD2 : b * c + -1 * a * d = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_04Rule014ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
