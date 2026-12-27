module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #1: rewriting as the same integral. -/
theorem rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluated.conditions
      rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluated.body rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluated.result
      rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluated_holds_real : rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluated_holds_complex : rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule001TwoLinearPowersTimesTwoLinearsUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.4 #4: raising `m` by 2. -/
theorem rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction.conditions
      rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction.body
        rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction.result
      rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn3, hn1, hn4, hk1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬(b * c + -(a * d)) ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).const_add _).mul_const _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (a + b * t) (m + 2) = P.pow (a + b * t) m * (a + b * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t) (m + 2) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  generalize hw3 : m + 2 = w3 at *
  generalize hw4 : (b * c + -(a * d)) ^ 2 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  grind

theorem rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_real : rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_complex : rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule004TwoLinearPowersTimesTwoLinearsReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate : CalculusRule := {rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction with
  id := rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate.conditions rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body
        rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate, rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨hq1, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = -n - 2 := by linear_combination hq1
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - 2) + 1) (r := P.pow (a + b * x) (-n - 2)
      * (a + b * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := (-n - 2) + 1 + -1) (r := P.pow (a + b
      * x) (-n - 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H9 (by linear_combination h)
  have hn3 : b ^ 2 * d * (b * c + -1 * a * d) * ((-n - 2) + 1) ≠ 0 := by
    rw [show b ^ 2 * d * (b * c + -1 * a * d) * ((-n - 2) + 1) = (n + 1) * d * b ^ 2 * (a * d - b
        * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H4)) (pow_ne_zero _ H2)) (hn2)
  refine ⟨⟨hp1.1, H11⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, mul_ne_zero (pow_ne_zero _ (H2)) (H4)⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : (-n - 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n - 2) = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : (-n - 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_04Rule002TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate : CalculusRule := {rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction with
  id := rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.conditions rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body
        rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate, rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn3 : a * d - b * c ≠ 0 := fun h => H6 (by linear_combination h)
  have hn4 : b * d * (b * c + -1 * a * d) ^ 2 * (m + 1) * (n + 1) ≠ 0 := by
    rw [show b * d * (b * c + -1 * a * d) ^ 2 * (m + 1) * (n + 1) = (m + 1) * (n + 1) * b * d
        * (a * d - b * c) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (hn2)) (H1)) (H2))
        (pow_ne_zero _ hn3)
  refine ⟨⟨hp1.1, hp2.1⟩, ⟨⟨⟨hn4, hp1.1⟩, hp2.1⟩, hn4⟩, ?_⟩
  have hn5 : b * c + -1 * a * d ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn6 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : n + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : n + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_04Rule003TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
