module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction.conditions rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction.body rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction.result rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, hq1, H2, -, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨hp2.1, ⟨⟨H8, mul_ne_zero (mul_ne_zero (H6) (H4)) (H9)⟩, mul_ne_zero (H6) (H7)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) n * b *
      (a * d * n - b * c + b * d * n * I.sin (e + f * x) - b * d * I.sin (e + f * x)))) / (a *
      (c + d * I.sin (e + f * x)) * (a + b * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) n *
      (a * d * n - b * c + b * d * n * I.sin (e + f * x) - b * d * I.sin (e + f * x))) / (a * b *
      (c + d * I.sin (e + f * x)) * (a + b * I.sin (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize I.cos (e + f * x) = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction_holds_real : rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction_holds_complex : rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.body)
      rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.result rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨H1, hq1, H2, Hg1, ⟨k1, hi1⟩, H3, H4, H5, H6⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : f * (2 * ((k1 : 𝕜) / 2) + 1) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * ((k1 : 𝕜) / 2) + 1) * I.root (a + b * I.sin (e + f * x)) 2 = f * I.root
        (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (H5) ((L.root_ne_zero H8 H7))) (hn1)
  have hn3 : b * (2 * ((k1 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show b * (2 * ((k1 : 𝕜) / 2) + 1) = b * ((k1 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (H4) (hn1)
  refine ⟨⟨H8, hp2.1⟩, ⟨⟨⟨H9, H8, hn2⟩, hn3⟩, fun _ => H7⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * b * (a * d *
      (k1 : 𝕜) - b * c + b * d * I.sin (e + f * x) * (k1 : 𝕜) - b * d * I.sin (e + f * x)))) /
      (I.root (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 1) * (a + b * I.sin (e + f * x)) *
      (c + d * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a * d *
      (k1 : 𝕜) - b * c - b * d * I.sin (e + f * x) * (k1 : 𝕜) - b * d * I.sin (e + f * x))) /
      (b * I.root (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 1) * (c + d * I.sin
      (e + f * x)))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a * d *
      (k1 : 𝕜) - b * c + b * d * I.sin (e + f * x) * (k1 : 𝕜) - b * d * I.sin (e + f * x))) /
      (b * I.root (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 1) * (a + b * I.sin (e + f * x)) *
      (c + d * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 H7)
  have hx2 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : 2 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (k1 : 𝕜) + 1 = 2 * ((k1 : 𝕜) / 2) + 1 by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : 2 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl))⟩,
    ((rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl))⟩,
    ((rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.body)
      rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.result rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6⟩ := hc
  have hv1 : a * d + b * c ≠ 0 := fun h => (mul_ne_zero H2 (pow_ne_zero 2 H4))
      (by linear_combination (-1) * ((a * d - b * c) * h + (-d ^ 2) * hq1))
  obtain ⟨H7, H8, H9, H10⟩ := hF
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (c + d * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x))) 1 H9
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true] at H10 ⊢
  have hn1 : f * (b * c + a * d) * I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin
      (e + f * x)) 2 ≠ 0 := by
    rw [show f * (b * c + a * d) * I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin
        (e + f * x)) 2 = f * I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin
        (e + f * x)) 2 * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) ((L.root_ne_zero H8 H7))) ((L.root_ne_zero hr1
        (L.pow.ne_zero _ _ H9)))) (hv1)
  refine ⟨⟨⟨⟨H8, hr1⟩, hn1⟩, fun _ => H7, fun _ => (L.pow.ne_zero _ _ H9)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((b ^ 2 * (a * d + b * c + 2 * b * d * I.sin (e + f * x))) / (I.root
      (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 * (a + b * I.sin
      (e + f * x)) * (c + d * I.sin (e + f * x)) * (a * d + b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((-1) / (I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin
      (e + f * x)) 2 * (c + d * I.sin (e + f * x)))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-(a * d) - b * c - 2 * b * d * I.sin (e + f * x)) / (I.root
      (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 * (a + b * I.sin
      (e + f * x)) * (c + d * I.sin (e + f * x)) * (a * d + b * c))) hq1 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 H7)
  have hx2 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))
  have hn2 : b * c + a * d ≠ 0 := fun h => hv1 (by linear_combination h)
  have hx3 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  rw [show a * d + b * c = b * c + a * d by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (c + d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : b * c + a * d = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : c + d * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.heads rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.heads rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

end

end OSR.Rubi
