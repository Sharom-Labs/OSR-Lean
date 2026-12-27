module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
public import OSR.Toolkit.TrigReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantAngle

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_01_02_01Rule061TwoPowersOfLinearInSinReduction` where the denominators of the result are not zero. -/
def rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate : CalculusRule := {rubi04_01_02_01Rule061TwoPowersOfLinearInSinReduction with
  id := rubi04_01_02_01Rule061TwoPowersOfLinearInSinReduction.id ++ "Nondegenerate"
  conditions := rubi04_01_02_01Rule061TwoPowersOfLinearInSinReduction.conditions ++ [.ne (.app2 .add (.var "m") (.var "n")) (.int 0)]}

theorem rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate.conditions rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate.body
        rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate.result rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate, rubi04_01_02_01Rule061TwoPowersOfLinearInSinReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3, Ho1, -, -, -, -, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, H10⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 2) (r := P.pow (a + b * I.sin
      (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 2 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 3)⁻¹) 1 (-3) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1 * 3) (r := P.pow (a + b * I.sin
      (e + f * x)) m * ((a + b * I.sin (e + f * x)) ^ 3)⁻¹) 1 (-3) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, H10⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H6) (H5)) (H8)⟩, mul_ne_zero
      (H6) (H8)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * b ^ 2 * (a * d * n + a * d + b * c * m - 2 * b * c + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) - b * d * I.sin (e + f * x)))) / (d * (m + n) *
      (a + b * I.sin (e + f * x)) ^ 3)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_01_02_01Rule061TwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule062SqrtSinOverThreeHalvesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule062SqrtSinOverThreeHalvesPowerOfLinearInSinReduction.conditions rubi04_01_02_01Rule062SqrtSinOverThreeHalvesPowerOfLinearInSinReduction.body rubi04_01_02_01Rule062SqrtSinOverThreeHalvesPowerOfLinearInSinReduction.result rubi04_01_02_01Rule062SqrtSinOverThreeHalvesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_01Rule062SqrtSinOverThreeHalvesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_01Rule062SqrtSinOverThreeHalvesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H7
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hn1 : 0 ^ 2 - d ^ 2 ≠ 0 := by
    rw [show 0 ^ 2 - d ^ 2 = (-1) * d ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hn2 : I.sin (e + f * x) ≠ 0 := fun h => W.ne_zero 0 d e f x H3 hn1
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1)
          (by linear_combination d * h)
  have hn3 : d * I.sin (e + f * x) ≠ 0 := by
    rw [show d * I.sin (e + f * x) = d * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H2) (hn2)
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (d * I.sin
      (e + f * x)) 2 * (d * I.sin (e + f * x))) 1 (L.root_pow _ _ H6 hn3)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true] at H8 ⊢
  have hn4 : I.root (d * I.sin (e + f * x)) 2 * (d * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (d * I.sin (e + f * x)) 2 * (d * I.sin (e + f * x)) = d * I.sin
        (e + f * x) * I.root (d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (hn2)) ((L.root_ne_zero H6 hn3))
  have hn5 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn6 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn7 : f * (a ^ 2 + -1 * b ^ 2) * I.root (a + b * I.sin (e + f * x)) 2 * I.root (d * I.sin
      (e + f * x)) 2 ≠ 0 := by
    rw [show f * (a ^ 2 + -1 * b ^ 2) * I.root (a + b * I.sin (e + f * x)) 2 * I.root (d * I.sin
        (e + f * x)) 2 = f * I.root (a + b * I.sin (e + f * x)) 2 * I.root (d * I.sin
        (e + f * x)) 2 * (a - b) * (a + b) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero hr1
        (L.pow.ne_zero _ _ H7)))) ((L.root_ne_zero H6 hn3))) (hn5)) (hn6)
  refine ⟨⟨hr1, Or.inr hp2.1, hn4⟩, ⟨⟨⟨⟨hr1, H6⟩, hn7⟩, H1⟩, fun _ => (L.pow.ne_zero _ _ H7),
      fun _ => hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((a * d * (a + 2 * b * I.sin (e + f * x))) / (I.sin (e + f * x) * I.root
      (a + b * I.sin (e + f * x)) 2 * I.root (d * I.sin (e + f * x)) 2 * (a - b) * (a + b) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-d) / (I.sin (e + f * x) * I.root (a + b * I.sin (e + f * x)) 2 * I.root
      (d * I.sin (e + f * x)) 2 * (a - b) * (a + b))) hs1 ?_
  have hs2 := L.root_sq _ H6
  refine eq_of_eq_add_mul_sub ((-1) / (I.root (a + b * I.sin (e + f * x)) 2 * I.root (d * I.sin
      (e + f * x)) 2 * (a + b * I.sin (e + f * x)))) hs2 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx2 : I.root (d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H6 hn3)
  have hx3 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn8 : a - b ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn9 : a + b ≠ 0 := fun h => hn6 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (d * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a ^ 2 + -1 * b ^ 2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : a - b = D3 at *
  generalize eD4 : a + b = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  ring

theorem rubi04_01_02_01Rule062SqrtSinOverThreeHalvesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule062SqrtSinOverThreeHalvesPowerOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule062SqrtSinOverThreeHalvesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule062SqrtSinOverThreeHalvesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule062SqrtSinOverThreeHalvesPowerOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule062SqrtSinOverThreeHalvesPowerOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion.conditions rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion.body rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion.result rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H3, H6, hn9⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H9
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true] at H10 ⊢
  have hn1 : c - d ≠ 0 := fun h => H3 (by linear_combination (c + d) * h)
  have hn2 : c + d ≠ 0 := fun h => H3 (by linear_combination (c - d) * h)
  have hn3 : c ^ 2 - d ^ 2 ≠ 0 := by
    rw [show c ^ 2 - d ^ 2 = (c - d) * (c + d) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : c + d * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined c d e f x H6 hn3
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination 1 * h)
  have hn5 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn6 : I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))) ((L.root_ne_zero H8 hn5))
  have hn7 : I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * I.root (c + d * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))) ((L.root_ne_zero H8 hn5))) ((L.pow.ne_zero _ _ H9))
  refine ⟨⟨⟨⟨hr1, H8⟩, hn6⟩, ⟨Or.inr hp1.1, H8⟩, hn7⟩, ⟨hn9, hn9⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))
  have hx2 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 hn5)
  have hx3 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.root (c + d * X1) 2 = X3 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * X1) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(b * X1) + X2 ^ 2) + -1 * b = D1 at *
  generalize eD2 : (-(b * X1) + X2 ^ 2) + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion_holds_real : rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion_holds_complex : rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule063SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
