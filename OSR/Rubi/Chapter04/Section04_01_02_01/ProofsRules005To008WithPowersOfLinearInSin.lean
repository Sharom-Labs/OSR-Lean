module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01_02.Lemmas
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting_holds_real_integer_exponents : rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting.Holds .real := by
  let r := rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting
  intro env guards t source
  have g0 := guards _ (show r.conditions[0]! ∈ r.conditions by simp [r,rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting])
  have g1 := guards _ (show r.conditions[1]! ∈ r.conditions by simp [r,rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting])
  norm_num [r,rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting,Condition.Holds, Defined, eval, FieldInterpretation.real] at g0 g1
  have domains : ∀ᶠ w in 𝓝 t, True ∧ Section04_01_02.productOfSqrtsOfLinearInSin env w ≠ 0 ∧ Real.cos (Toolkit.ePlusFTimesValue env w) ≠ 0 ∧
      (Real.cos (Toolkit.ePlusFTimesValue env w) * (Section04_01_02.productOfSqrtsOfLinearInSin env w)⁻¹)^2 = (env "a" * env "c")⁻¹ := by
    filter_upwards [source] with w hw
    norm_num [rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting, Defined, eval, FieldInterpretation.real] at hw
    obtain ⟨sn,hu,hv,hp⟩ : True ∧
        0 ≤ env "a" + env "b" * Real.sin (Toolkit.ePlusFTimesValue env w) ∧
        0 ≤ env "c" + env "d" * Real.sin (Toolkit.ePlusFTimesValue env w) ∧ Section04_01_02.productOfSqrtsOfLinearInSin env w ≠ 0 := by
      unfold Section04_01_02.productOfSqrtsOfLinearInSin Toolkit.ePlusFTimesValue
      simp only [ne_eq,mul_eq_zero,not_or]
      tauto
    exact ⟨sn,hp,Section04_01_02.sine_substitution_point_sq_eq g1 g0 (Real.sin_sq_add_cos_sq _) (Real.sq_sqrt hu) (Real.sq_sqrt hv) hp⟩
  obtain ⟨sn,pn,cn,_⟩ := domains.self_of_nhds
  have ct : ContinuousAt (fun w => Real.cos (Toolkit.ePlusFTimesValue env w) * (Section04_01_02.productOfSqrtsOfLinearInSin env w)⁻¹) t := by
    apply ContinuousAt.mul
    · unfold Toolkit.ePlusFTimesValue; fun_prop
    · apply ContinuousAt.inv₀ _ pn
      unfold Section04_01_02.productOfSqrtsOfLinearInSin Toolkit.ePlusFTimesValue; fun_prop
  have eq := Section04.locally_constant_of_square ct (mul_ne_zero cn (inv_ne_zero pn)) (domains.mono fun _ h => h.2.2.2)
  constructor
  · intro j hj
    simp only [rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting, List.mem_cons, List.not_mem_nil, or_false] at hj
    subst j
    filter_upwards [domains] with w hw
    obtain ⟨hs,_,hc,_⟩ := hw
    norm_num [rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting,Defined,eval,FieldInterpretation.real,Toolkit.ePlusFTimesValue] at hs hc ⊢
    tauto
  · intro Φ hΦ
    have dΦ := hΦ r.integrals[0]! (by simp [r,rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting])
    norm_num [r,rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting,eval,FieldInterpretation.real] at dΦ
    constructor
    · filter_upwards [source] with w hw
      norm_num [rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues] at hw ⊢
      tauto
    · have hC : HasDerivAt (Φ "osrIntegral1") ((Real.cos (Toolkit.ePlusFTimesValue env t))⁻¹) t := by simpa [Toolkit.ePlusFTimesValue,mul_inv_rev] using dΦ
      have h := hC.const_mul (Real.cos (Toolkit.ePlusFTimesValue env t) * (Section04_01_02.productOfSqrtsOfLinearInSin env t)⁻¹)
      have hd : (Real.cos (Toolkit.ePlusFTimesValue env t) * (Section04_01_02.productOfSqrtsOfLinearInSin env t)⁻¹)*((Real.cos (Toolkit.ePlusFTimesValue env t))⁻¹) = (Section04_01_02.productOfSqrtsOfLinearInSin env t)⁻¹ := by field_simp [cn]
      rw [hd] at h
      have feq : eval FieldInterpretation.real (Function.update env rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting.x t) rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting.body = (Section04_01_02.productOfSqrtsOfLinearInSin env t)⁻¹ := by
        norm_num [rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting,eval,FieldInterpretation.real,Section04_01_02.productOfSqrtsOfLinearInSin,Toolkit.ePlusFTimesValue,mul_inv_rev]
      rw [feq]
      apply h.congr_of_eventuallyEq
      filter_upwards [eq] with w hw
      norm_num [rubi04_01_02_01Rule008OneOverTwoSqrtsOfLinearInSinRewriting,eval,FieldInterpretation.real,assignmentWithIntegralValues,Section04_01_02.productOfSqrtsOfLinearInSin,Toolkit.ePlusFTimesValue,mul_inv_rev] at hw ⊢
      exact Or.inl hw

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction.conditions rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction.body rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction.result rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, hq2, ⟨k1, hi1⟩, Hg1, Ho1, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H7 (by push_cast; ring)
  have hb1 : (a + b * I.sin (e + f * x)) ^ k1 = (a + b * I.sin (e + f * x)) ^ k1 := rfl
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) ^ k1) k1 H7
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz1 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
      (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb2 : (a + b * I.sin (e + f * x)) ^ (k1 - 1) = (a + b * I.sin (e + f * x)) ^ k1 *
      (a + b * I.sin (e + f * x))⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2 + -1 * 1) (r :=
      I.root (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 * (a + b * I.sin
      (e + f * x))⁻¹)) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
          rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hz2 : (a + b * I.sin (e + f * x)) ^ (k1 - 2) = (a + b * I.sin (e + f * x)) ^ k1 *
      ((a + b * I.sin (e + f * x)) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-2)
      (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb3 : (a + b * I.sin (e + f * x)) ^ (k1 - 2) = (a + b * I.sin (e + f * x)) ^ k1 *
      ((a + b * I.sin (e + f * x)) ^ 2)⁻¹ := hz2
  have hp3 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) + 1 / 2 + -1 * 1 + -1)
      (r := I.root (a + b * I.sin (e + f * x)) 2 * ((a + b * I.sin (e + f * x)) ^ k1 *
      ((a + b * I.sin (e + f * x)) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by
          rw [hb3] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : 2 * n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * (2 * n + 1) ≠ 0 := by
    rw [show f * (2 * n + 1) = f * (2 * n + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  have hn3 : d * (2 * n + 1) ≠ 0 := by
    rw [show d * (2 * n + 1) = d * (2 * n + 1) by ring]
    exact mul_ne_zero (H6) (hn1)
  refine ⟨⟨hp2.1, hp5.1⟩, ⟨⟨⟨hp2.1, H8⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * (a + b * I.sin
      (e + f * x)) ^ k1 * b ^ 2 * I.root (a + b * I.sin (e + f * x)) 2 * (2 * a * n - 2 * a *
      (k1 : 𝕜) + a + 2 * b * n * I.sin (e + f * x) + 2 * b * I.sin (e + f * x) *
      (k1 : 𝕜) - b * I.sin (e + f * x))) / ((2 * n + 1) * (a - b * I.sin (e + f * x)) *
      (a + b * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * (a + b * I.sin
      (e + f * x)) ^ k1 * I.root (a + b * I.sin (e + f * x)) 2 * (2 * a * n - 2 * a *
      (k1 : 𝕜) + a + 2 * b * n * I.sin (e + f * x) + 2 * b * I.sin (e + f * x) *
      (k1 : 𝕜) - b * I.sin (e + f * x)))) / ((2 * n + 1) * (a - b * I.sin (e + f * x)) *
      (a + b * I.sin (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn6 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize (a + b * X1) ^ k1 = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : -(a * d) / b + d * X1 = D2 at *
  generalize eD3 : 2 * n + 1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule006TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm.body)
      rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm.result rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, hq2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := -(a * d) / b + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.sin (e + f * x)) n * (-(a * d) / b + d * I.sin (e + f * x))⁻¹) 1
      (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : 2 * n + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination (1 / 2) * h)
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.sin (e + f * x)) 2 = f * I.root (a + b * I.sin
        (e + f * x)) 2 * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) ((L.root_ne_zero H9 H8))) (hn1)
  refine ⟨⟨⟨H10, H9, hn2⟩, fun _ => H8⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.sin (e + f * x)) n * b ^ 2 *
      (2 * a * n + a + 2 * b * n * I.sin (e + f * x) - b * I.sin (e + f * x))) / (I.root
      (a + b * I.sin (e + f * x)) 2 * (2 * n + 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((-P.pow (-(a * d) / b + d * I.sin (e + f * x)) n) / I.root (a + b * I.sin
      (e + f * x)) 2) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.sin (e + f * x)) n *
      (2 * a * n + a + 2 * b * n * I.sin (e + f * x) - b * I.sin (e + f * x)))) / (I.root
      (a + b * I.sin (e + f * x)) 2 * (2 * n + 1) * (a - b * I.sin (e + f * x)) * (a + b * I.sin
      (e + f * x)))) hq2 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 H8)
  have hx2 : -(a * d) / b + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn3 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn4 : a - b * I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by
    rw [show -(a * d) / b + d * I.sin (e + f * x) = (a - b * I.sin (e + f * x)) * (-d / b) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.sin (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm.heads rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm.heads rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.complexWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_01_02_01Rule005SqrtOfLinearInSinTimesPowerOfLinearInSinClosedForm_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

end

end OSR.Rubi
