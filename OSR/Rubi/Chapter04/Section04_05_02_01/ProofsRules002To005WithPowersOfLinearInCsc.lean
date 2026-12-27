module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules002To046
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.CosecantReduction
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.5.2.1 #2: `(a + b csc) (c + d csc) = -a c cot²`. -/
theorem rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting.conditions
      rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting.body rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting.result
      rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  obtain ⟨q1, q2, M, hM⟩ := hcs
  have hM := (I.toInt?_eq _ _).1 hM
  subst hM
  obtain ⟨⟨h4, h1⟩, -, h2⟩ := hF
  have h3 : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := h4.mono fun x h => fc.csc_ne _ h
  have i1 : 2 * (M : 𝕜) = ((2 * M : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [K.pow_two] at q2
  simp only [i1, K.pow_int]
  have ha : a ≠ 0 := by
    rintro rfl
    have hb : b = 0 := by simpa using q2
    exact K.ne_zero _ _ h1.self_of_nhds (by rw [hb]; ring)
  have hbd : b * d = -(a * c) := by
    apply mul_left_cancel₀ ha
    linear_combination b * q1 + c * q2
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → (a + b * I.fn .csc (e + f * x)) *
    (c + d * I.fn .csc (e + f * x)) = (-(a * c)) * I.fn .cot (e + f * x) ^ 2 := by
    intro x s0
    have hs := fc.sq (e + f * x)
    rw [fc.cot_eq, fc.csc_eq]
    field_simp
    linear_combination hbd + I.sin (e + f * x) * q1 + a * c * hs
  have hc : c ≠ 0 := by
    intro h0
    have h := mul_ne_zero (K.ne_zero _ _ h1.self_of_nhds) (K.ne_zero _ _ h2.self_of_nhds)
    rw [e1 t h3.self_of_nhds, h0] at h
    simp at h
  have hv : ∀ᶠ x in 𝓝 t, I.fn .cot (e + f * x) ≠ 0 := by
    filter_upwards [h1, h2, h3] with x h1 h2 h3 h0
    have h := mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)
    rw [e1 x h3, h0] at h
    simp at h
  refine ⟨⟨⟨h3.mono fun x h => fc.cot_of _ h, hv.mono fun x h => K.int_defined _ _ h⟩, h4, h2.mono
    fun x h => K.defined_of_eq_add_int (-M) h (by push_cast; ring)⟩, fun Φ h =>
    ⟨K.int_defined _ _ (neg_ne_zero.2 (mul_ne_zero ha hc)), ?_⟩⟩
  refine (h.const_mul _).congr_deriv ?_
  have v0 := hv.self_of_nhds
  have b1 := K.ne_zero _ _ h1.self_of_nhds
  have b2 := K.ne_zero _ _ h2.self_of_nhds
  have e2 := congrArg (· ^ M) (e1 t h3.self_of_nhds)
  simp only [mul_zpow] at e2
  rw [K.pow_eq_pow_mul_zpow (-M) b2 (show n + -(M : 𝕜) = n + ((-M : ℤ) : 𝕜) by push_cast; ring), zpow_neg,
    zpow_mul]
  have b3 := zpow_ne_zero M b2
  field_simp
  first
    | linear_combination -P.pow (c + d * I.fn .csc (e + f * t)) n * e2
    | linear_combination P.pow (c + d * I.fn .csc (e + f * t)) n * e2
    | grind

theorem rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting_holds_real : rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting_holds_complex : rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule002TwoPowersOfLinearInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.body)
      rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.result rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1 * 1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1 * 1 + -1) (r :=
      P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * ((-(a * d) / b + d * I.fn .csc
      (e + f * x)) ^ 2)⁻¹) 1 (-2) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 2 * n - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination h)
  have hn2 : f * (2 * n + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + -1 * 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * n - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero H10 H8))) (hn1)
  refine ⟨⟨⟨H11, H10⟩, H11, hp1.1⟩, ⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H11, hp1.1⟩, ⟨H11, H10⟩,
      hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl, fun _ => H8⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a ^ 2 *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n + a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n + b ^ 2 * I.fn .csc
      (e + f * x) ^ 2))) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n - 1) *
      (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * b * I.fn .csc
      (e + f * x)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (a - b * I.fn .csc
      (e + f * x)))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * I.fn .csc
      (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n + a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n + b ^ 2 * I.fn .csc
      (e + f * x) ^ 2))) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n - 1) *
      (a + b * I.fn .csc (e + f * x)) * (a - b * I.fn .csc (e + f * x)) ^ 2)) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 H8)
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : 2 * n + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show 2 * n - 1 = 2 * n + -1 * 1 by ring]
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + -1 * 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_02_01Rule004SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.body)
      rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.result rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨hq1, hq2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : c = -(a * d) / b := (eq_div_iff (H2)).2 (by linear_combination hq1)
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := -(a * d) / b + d * I.fn .csc (e + f * x)) (e := n + 1) (r := P.pow
      (-(a * d) / b + d * I.fn .csc (e + f * x)) n * (-(a * d) / b + d * I.fn .csc
      (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : 2 * n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * n + 1) * I.root (a + b * I.fn .csc (e + f * x)) 2 = f * I.root
        (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) ((L.root_ne_zero H10 H8))) (hn1)
  refine ⟨⟨⟨H11, H10⟩, H11, hp2.1⟩, ⟨⟨⟨⟨(L.fn.cot_of _ (L.fn.csc_ne _ H7)), H11, H12⟩, ⟨H11, H10⟩,
      hn2⟩, H4⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _ (L.fn.csc_ne _ H7)) rfl,
      fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H11 rfl, fun _ => H8⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * a *
      (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) (L.fn.cot_sq_eq_csc_sq_sub_one
      (L.fn.csc_ne _ H7)) ?_
  have hs1 := L.root_sq _ H10
  refine eq_of_eq_add_mul_sub ((-(P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * b * I.fn .csc
      (e + f * x))) / (a * I.root (a + b * I.fn .csc (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (-(a * d) / b + d * I.fn .csc (e + f * x)) n * I.fn .csc
      (e + f * x) ^ 2 * (2 * a ^ 2 - 2 * a * b * I.fn .csc (e + f * x) * n - a * b * I.fn .csc
      (e + f * x) - 2 * b ^ 2 * I.fn .csc (e + f * x) ^ 2 * n - b ^ 2 * I.fn .csc
      (e + f * x) ^ 2)) / (a * I.root (a + b * I.fn .csc (e + f * x)) 2 * (2 * n + 1) *
      (a - b * I.fn .csc (e + f * x)) * (a + b * I.fn .csc (e + f * x)))) hq2 ?_
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H10 H8)
  have hx2 : -(a * d) / b + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : 2 * n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn4 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show -(a * d) / b + d * I.fn .csc (e + f * x) = (a - b * I.fn .csc (e + f * x)) *
        (-d / b) by (generalize I.fn .csc (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn5 : a - b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (-(a * d) / b + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : -(a * d) / b + d * X1 = D1 at *
  generalize eD2 : 2 * n + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : a - b * X1 = D4 at *
  field_simp
  subst eD1 eD2 eD3 eD4
  field_simp
  ring

theorem rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.realWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_cosecant_sum
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_05_02_01Rule005SqrtOfLinearInCscTimesPowerOfLinearInCscReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

end OSR.Rubi
