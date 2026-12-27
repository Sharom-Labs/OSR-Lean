module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules002To029
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
public import OSR.Toolkit.MonomialPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- Evaluated Rubi integer test binding parameter n. -/
theorem rubi04_01_01_01Rule026PowerOfLinearInSinReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_01_01Rule026PowerOfLinearInSinReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_01_01Rule026PowerOfLinearInSinReduction.conditions[2]! ∈ rubi04_01_01_01Rule026PowerOfLinearInSinReduction.conditions by simp [rubi04_01_01_01Rule026PowerOfLinearInSinReduction])
  norm_num [rubi04_01_01_01Rule026PowerOfLinearInSinReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.0.1 #21: the prefactor `(b cos)ⁿ (b sec)ⁿ` is locally constant. -/
theorem rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting_holds_real : rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting.conditions
    rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting.body rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting.result
      rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨h1, h2, h3⟩ := hF
  simp only [fc.sec_eq] at *
  have h4 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b * FieldInterpretation.real.cos (e + f * x)) n :=
    h3.mono fun x h => by simpa using Section04.real_powDefined_mul_inv h
  refine ⟨⟨h1, h4, h4.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h => ⟨⟨h4, h2, h3⟩, ?_⟩⟩
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero (Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.cos (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h4.self_of_nhds h3.self_of_nhds) h ?_
  have n1 := A.ne_zero _ _ h4.self_of_nhds
  field_simp

/-- The real scaled reciprocal has the same sign as its source base, regardless of order. -/
def rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingWithoutOrderSelectors : CalculusRule :=
  { rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting with
    id := "integration.rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingWithoutOrderSelectors"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.1 (a sin)^m (b trg)^n:21"
    conditions := [] }

theorem rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingWithoutOrderSelectors_holds_real : rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingWithoutOrderSelectors.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingWithoutOrderSelectors.conditions
    rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingWithoutOrderSelectors.body rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingWithoutOrderSelectors.result
      rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingWithoutOrderSelectors.integrals
  intro env _ t hF
  simp [rubi04_01_00_01Rule027SinPowerTimesSecPowerRewritingWithoutOrderSelectors, rubi04_01_00_01Rule027SinPowerTimesSecPowerRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨h1, h2, h3⟩ := hF
  simp only [fc.sec_eq] at *
  have h4 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b * FieldInterpretation.real.cos (e + f * x)) n :=
    h3.mono fun x h => by simpa using Section04.real_powDefined_mul_inv h
  refine ⟨⟨h1, h4, h4.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h => ⟨⟨h4, h2, h3⟩, ?_⟩⟩
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero (Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.cos (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h4.self_of_nhds h3.self_of_nhds) h ?_
  have n1 := A.ne_zero _ _ h4.self_of_nhds
  field_simp

end

section
open OSR OSR.Calculus

/-- `rubi4101r20` with the condition `f ≠ 0`. -/
def rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction with
    id := rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #20: raising `m` by 2. -/
theorem rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate.body
        rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate.result
      rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate, rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.fn UnaryOperation.sec (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.fn UnaryOperation.sec (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.fn UnaryOperation.sec (e + f * t)) (n + (-1)) = P.pow (b * I.fn UnaryOperation.sec (e + f * t))
    n / (b * I.fn UnaryOperation.sec (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a * I.sin (e + f * t)) (m + 1) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + 2) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.sec_eq] at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) (n + (-1)) = W1 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 1) = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 2) = W3 at *
  generalize P.pow (b * (I.cos (e + f * t))⁻¹) n = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting.conditions rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting.body rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting.result rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hF
  have hp1 := L.shift (v := b * I.fn .sec (e + f * x)) (e := n + 1) (r := P.pow (b * I.fn .sec
      (e + f * x)) n * (b * I.fn .sec (e + f * x))) 1 1 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hn1 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination I.fn .sec (e + f * x) * h)
  have hc1 : PowerHasValue P (b ^ 2) (n + 1) _ := (PowerHasValue.of (Mo.sq (n + 1) (u := b) hn1)).congr
      (by first | ring1 | (field_simp <;> ring))
  have hm1 : PowerHasValue P (b * I.cos (e + f * x)) (n + 1) ((P.pow (b * I.fn .sec (e + f * x)) n *
      (b * I.fn .sec (e + f * x)))⁻¹ * P.pow (b ^ 2) (n + 1)) := (Mo.mul (Mo.inv hp1) hc1).congr
      (by have hz0 : b ≠ 0 := hn1; simp only [L.fn.sec_eq]; first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := b * I.cos (e + f * x)) (e := n + 1) (r := (P.pow (b * I.fn .sec
      (e + f * x)) n * (b * I.fn .sec (e + f * x)))⁻¹ * P.pow (b ^ 2) (n + 1)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := b * I.cos (e + f * x)) (e := n + 1 + -1) (r := (P.pow (b * I.fn .sec
      (e + f * x)) n * (b * I.fn .sec (e + f * x)))⁻¹ * P.pow (b ^ 2) (n + 1) * (b * I.cos
      (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := b * I.fn .sec (e + f * x)) (e := n + 1 + -1) (r := P.pow (b * I.fn .sec
      (e + f * x)) n) 1 0 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := b * I.cos (e + f * x)) (e := n) (r := (P.pow (b * I.fn .sec
      (e + f * x)) n * (b * I.fn .sec (e + f * x)))⁻¹ * P.pow (b ^ 2) (n + 1) * (b * I.cos
      (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hx1 : P.pow (b * I.fn .sec (e + f * x)) n ≠ 0 := (L.pow_ne H3)
  have hx2 : I.cos (e + f * x) ≠ 0 := (L.fn.sec_ne _ H2)
  have hx3 : I.fn .sec (e + f * x) ≠ 0 := (L.fn.sec_ne_zero H2)
  have hn4 : (P.pow (b * I.fn .sec (e + f * x)) n * (b * I.fn .sec (e + f * x)))⁻¹ * P.pow (b ^ 2)
      (n + 1) * (b * I.cos (e + f * x))⁻¹ ≠ 0 := by
    rw [show (P.pow (b * I.fn .sec (e + f * x)) n * (b * I.fn .sec (e + f * x)))⁻¹ * P.pow (b ^ 2)
        (n + 1) * (b * I.cos (e + f * x))⁻¹ = (P.pow (b ^ 2) (n + 1)) / (P.pow (b * I.fn .sec
        (e + f * x)) n * I.cos (e + f * x) * I.fn .sec (e + f * x) * b ^ 2) by
        (generalize P.pow (b ^ 2) (n + 1) = X6 at *; generalize I.cos
          (e + f * x) = X5 at *; generalize P.pow (b * I.fn .sec
          (e + f * x)) n = X4 at *; generalize I.fn .sec (e + f * x) = X2 at *; field_simp <;>
          ring)]
    exact div_ne_zero ((L.pow_ne hc1.1)) (mul_ne_zero (mul_ne_zero (mul_ne_zero ((L.pow_ne H3))
        ((L.fn.sec_ne _ H2))) ((L.fn.sec_ne_zero H2))) (pow_ne_zero _ hn1))
  have hn5 : b ^ 2 ≠ 0 := by
    rw [show b ^ 2 = b ^ 2 by ring]
    exact pow_ne_zero _ hn1
  refine ⟨⟨H1, hp5.1, hn4⟩, ⟨⟨⟨hn5, hp2.1⟩, H2, hp1.1⟩, fun _ => FunctionHasDerivativeAt.sec L.fn H2 rfl⟩,
      fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (b ^ 2) (n + 1) * f * ψ * (n + 1)) / b ^ 2) (L.fn.tan_eq_sin_mul_sec
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((I.fn .sec (e + f * x) * (P.pow (a * I.sin (e + f * x)) m * P.pow
      (b * I.fn .sec (e + f * x)) n * b ^ 2 * I.cos (e + f * x) + P.pow (b ^ 2)
      (n + 1) * f * n * I.sin (e + f * x) * ψ + P.pow (b ^ 2) (n + 1) * f * I.sin
      (e + f * x) * ψ)) / (I.cos (e + f * x) * b ^ 2)) (L.fn.cos_eq_inv_sec (e + f * x)) ?_
  have hc2 : PowerHasValue P (b ^ 2) (n + 1) _ := (PowerHasValue.of (Mo.sq (n + 1) (u := b) hn1)).congr
      (by first | ring1 | (field_simp <;> ring))
  have hm2 : PowerHasValue P (b ^ 2) (n + 1) (P.pow (b ^ 2) (n + 1)) := hc2.congr (by
      have hz0 : b ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := b ^ 2) (e := n + 1) (r := P.pow (b ^ 2) (n + 1)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx4 : P.pow (b ^ 2) (n + 1) ≠ 0 := (L.pow_ne hc1.1)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.fn .sec (e + f * x) = X2 at *
  generalize P.pow (a * X1) m = X3 at *
  generalize P.pow (b * X2) n = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize P.pow (b ^ 2) (n + 1) = X6 at *
  generalize I.tan (e + f * x) = X7 at *
  field_simp
  ring

theorem rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting_holds_real : rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting.HoldsForAllExponents .real := rubi04_01_00_01Rule028SinPowerTimesSecPowerRewriting_holds_of_laws InterpretationLaws.real .real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction_holds_complex : rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction_holds_real : rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule026SinPowerTimesSecPowerReduction, rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule026SinPowerTimesSecPowerReductionNondegenerate_holds_real.off_all_cuts_real
