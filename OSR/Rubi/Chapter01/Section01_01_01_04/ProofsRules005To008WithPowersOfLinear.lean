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
/-- 1.1.1.4 #7: rewriting as the same integral. -/
theorem rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluated.conditions
      rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluated.body rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluated.result
      rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_real : rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_complex : rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule007ThreeLinearPowersTimesLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1114c6` with the conditions `b ≠ 0` and `d ≠ 0`. -/
def rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction with
    id := rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 2)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 3)) (.int 0)] ++ [.ne (.var "b") (.int 0), .ne (.var
      "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.4 #6: rewriting as another integral. -/
theorem rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.conditions
      rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body
        rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result
      rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate, rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b ^ 2 = 0 := by grind
  have hg2 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_id' t).const_mul _).add_const _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : m + n + 2 = w1 at *
  generalize hw2 : m + n + 3 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_off_all_cuts : rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_04Rule006TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate : CalculusRule := {rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction with
  id := rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.conditions rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.body
        rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.result rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate, rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "g" = g, env "h" = h₀ at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨H11, H12⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H10 (by linear_combination h)
  have hn3 : b ^ 2 * d * (b * c + -1 * a * d) * (m + 1) * (m + n + 3) ≠ 0 := by
    rw [show b ^ 2 * d * (b * c + -1 * a * d) * (m + 1) * (m + n + 3) = (-1) * (m + 1)
        * (m + n + 3) * d * b ^ 2 * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H2)) (H5)) (pow_ne_zero _ H3)) (hn2)
  refine ⟨⟨hp1.1, H12⟩, ⟨⟨⟨hn3, hp1.1⟩, hp2.1⟩, hn3⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : m + n + 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_04Rule005TwoLinearPowersTimesTwoLinearsReductionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- `rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule := {rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction with
  id := rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "f")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)]}

theorem rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.conditions rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.body
        rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.result rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p, env "g" = g, env "h" = h₀ at *
  obtain ⟨⟨k1, rfl⟩, Ho1, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (k1 : 𝕜)) (r := (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hz1 : (a + b * x) ^ (k1 + 1) = (a + b * x) ^ k1 * (a + b
      * x) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (k1 : 𝕜) + 1) (r := (a + b * x) ^ k1 * (a + b
      * x)) (k1 + 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp3 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (k1 : 𝕜) + 1 + -1) (r := (a + b
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H7))
      (by ring) (rfl)
  have hp5 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f - b * e ≠ 0 := fun h => H6 (by linear_combination h)
  have hn3 : b * (b * e + -1 * a * f) * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * (b * e + -1 * a * f) * ((k1 : 𝕜) + 1) = (-1) * ((k1 : 𝕜) + 1) * b * (a * f - b
        * e) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H1)) (hn2)
  refine ⟨⟨⟨hp2.1, hp7.1⟩, H9⟩, ⟨⟨⟨⟨hp2.1, H8⟩, hp3.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : b * e + -1 * a * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize (a + b * x) ^ k1 = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : b * e + -1 * a * f = D2 at *
  generalize eD3 : (k1 : 𝕜) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_04Rule008ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
