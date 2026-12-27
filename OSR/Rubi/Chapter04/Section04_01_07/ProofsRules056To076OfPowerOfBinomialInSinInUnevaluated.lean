module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRules001To076
public import OSR.Toolkit.MonomialPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.7 #23: rewriting as the same integral. -/
theorem rubi04_01_07Rule056SinPowerTimesPowerOfBinomialInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule056SinPowerTimesPowerOfBinomialInSinUnevaluated.conditions
      rubi04_01_07Rule056SinPowerTimesPowerOfBinomialInSinUnevaluated.body rubi04_01_07Rule056SinPowerTimesPowerOfBinomialInSinUnevaluated.result
      rubi04_01_07Rule056SinPowerTimesPowerOfBinomialInSinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_07Rule056SinPowerTimesPowerOfBinomialInSinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_07Rule056SinPowerTimesPowerOfBinomialInSinUnevaluated_holds_real : rubi04_01_07Rule056SinPowerTimesPowerOfBinomialInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_07Rule056SinPowerTimesPowerOfBinomialInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_07Rule056SinPowerTimesPowerOfBinomialInSinUnevaluated_holds_complex : rubi04_01_07Rule056SinPowerTimesPowerOfBinomialInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_07Rule056SinPowerTimesPowerOfBinomialInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.7 #26: rewriting as the same integral. -/
theorem rubi04_01_07Rule063CosPowerTimesPowerOfBinomialInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule063CosPowerTimesPowerOfBinomialInSinUnevaluated.conditions
      rubi04_01_07Rule063CosPowerTimesPowerOfBinomialInSinUnevaluated.body rubi04_01_07Rule063CosPowerTimesPowerOfBinomialInSinUnevaluated.result
      rubi04_01_07Rule063CosPowerTimesPowerOfBinomialInSinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_07Rule063CosPowerTimesPowerOfBinomialInSinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_07Rule063CosPowerTimesPowerOfBinomialInSinUnevaluated_holds_real : rubi04_01_07Rule063CosPowerTimesPowerOfBinomialInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_07Rule063CosPowerTimesPowerOfBinomialInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_07Rule063CosPowerTimesPowerOfBinomialInSinUnevaluated_holds_complex : rubi04_01_07Rule063CosPowerTimesPowerOfBinomialInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_07Rule063CosPowerTimesPowerOfBinomialInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.1.7 #28: rewriting as the same integral. -/
theorem rubi04_01_07Rule070TanPowerTimesPowerOfBinomialInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule070TanPowerTimesPowerOfBinomialInSinUnevaluated.conditions
      rubi04_01_07Rule070TanPowerTimesPowerOfBinomialInSinUnevaluated.body rubi04_01_07Rule070TanPowerTimesPowerOfBinomialInSinUnevaluated.result
      rubi04_01_07Rule070TanPowerTimesPowerOfBinomialInSinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_01_07Rule070TanPowerTimesPowerOfBinomialInSinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_07Rule070TanPowerTimesPowerOfBinomialInSinUnevaluated_holds_real : rubi04_01_07Rule070TanPowerTimesPowerOfBinomialInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_07Rule070TanPowerTimesPowerOfBinomialInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_07Rule070TanPowerTimesPowerOfBinomialInSinUnevaluated_holds_complex : rubi04_01_07Rule070TanPowerTimesPowerOfBinomialInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_07Rule070TanPowerTimesPowerOfBinomialInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.1.7 #24: `cos^m = (1 - sin²)^(m/2)` for `m/2` a positive integer. -/
theorem rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting_holds_real : rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting.conditions
    rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting.body rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting.result
      rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting.integrals
  intro env hcs t hF
  simp [rubi04_01_07Rule060CosPowerOverBinomialInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m,
    env "n" = n at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Section04_01.real_sin_eq, Section04_01.real_cos_eq] at *
  obtain ⟨⟨k, hk⟩, -, -⟩ := hcs
  rw [FieldInterpretation.real.toInt?_eq] at hk
  obtain rfl : m = 2 * (k : ℝ) := by linarith
  obtain ⟨hC, hS, hA⟩ := hF
  refine ⟨⟨hC.mono fun x h => Or.inl (by
    rw [Section04_01.one_sub_sin_sq]
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 (Toolkit.base_ne_zero_of_pow_defined h)))), hS, hA⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  rw [Section04_01.one_sub_sin_sq, Section04.rpow_two_mul_intCast, show 2 * (k : ℝ) * 2⁻¹ = k by ring]

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingNondegenerate : CalculusRule := { rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting with
  id := rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)), .ne (.var "a") (.int 0)] }

theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingNondegenerate.conditions rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingNondegenerate.body
        rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingNondegenerate.result rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingNondegenerate, rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "d" = d,
      env "p" = p at *
  obtain ⟨Ho1, H1⟩ := hc
  have hn1 : 1 / a ≠ 0 := by
    rw [show 1 / a = (1) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (H1)
  have hc1 : PowerHasValue P (1 / a) p _ := Mo.powerHasValue_const_mul_sq Ho1 (1 / a) hn1 (by
      first | ring1 | (field_simp <;> ring)) L.pow H1
  have hn2 : a + b * c ^ 2 * I.sin (e + f * x) ^ 2 + 2 * b * c * I.cos (e + f * x) * d * I.sin
      (e + f * x) + b * I.cos (e + f * x) ^ 2 * d ^ 2 ≠ 0 := fun h => (L.pow.ne_zero _ _ hF)
      (by linear_combination h)
  have hn3 : a + b * c ^ 2 * I.sin (e + f * x) ^ 2 + 2 * b * c * I.cos (e + f * x) * d * I.sin
      (e + f * x) + b * I.cos (e + f * x) ^ 2 * d ^ 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hm1 : PowerHasValue P (1 + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 * a⁻¹) p (P.pow
      (a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2) p * P.pow (1 / a) p) := (Mo.mul
      (PowerHasValue.of hF) hc1).congr (by
      have hz0 : a ≠ 0 := H1; have hz1 : a + b * c ^ 2 * I.sin (e + f * x) ^ 2 + 2 * b * c * I.cos
        (e + f * x) * d * I.sin (e + f * x) + b * I.cos (e + f * x) ^ 2 * d ^ 2 ≠ 0 :=
        hn3; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := 1 + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 * a⁻¹)
      (e := p) (r := P.pow (a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2) p * P.pow
      (1 / a) p) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2) (e :=
      p + -1) (r := P.pow (a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2) p *
      (a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := 1 + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 * a⁻¹)
      (e := p + -1) (r := P.pow (a + b * (c * I.sin (e + f * x) + d * I.cos
      (e + f * x)) ^ 2) p * P.pow (1 / a) p * (1 + b * (c * I.sin (e + f * x) + d * I.cos
      (e + f * x)) ^ 2 * a⁻¹)⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨H1, hp1.1⟩, ⟨hF, ⟨H1, hp1.1⟩, mul_ne_zero ((L.pow_ne hF)) ((L.pow_ne hc1.1))⟩,
      fun ψ => ?_⟩
  have hc2 : PowerHasValue P (1 / a) p _ := Mo.powerHasValue_const_mul_sq Ho1 (1 / a) hn1 (by
      first | ring1 | (field_simp <;> ring)) L.pow H1
  have hm2 : PowerHasValue P (1 / a) p (P.pow (1 / a) p) := hc2.congr (by
      have hz0 : a ≠ 0 := H1; first | ring1 | (field_simp <;> ring))
  have hp4 := L.shift (v := 1 / a) (e := p) (r := P.pow (1 / a) p) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / a) p ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2) p ≠ 0 :=
      (L.pow_ne hF)
  have hx3 : a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 ≠ 0 :=
      (L.pow.ne_zero _ _ hF)
  have hn4 : 1 + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 * a⁻¹ ≠ 0 := by
    rw [show 1 + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 * a⁻¹ =
        ((a + b * c ^ 2 * I.sin (e + f * x) ^ 2 + 2 * b * c * I.cos (e + f * x) * d * I.sin
        (e + f * x) + b * I.cos (e + f * x) ^ 2 * d ^ 2)) / (a) by
        (generalize I.cos (e + f * x) = X2 at *; generalize I.sin
          (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (hn2) (H1)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.cos (e + f * x) = X2 at *
  generalize P.pow (a + b * (c * X1 + d * X2) ^ 2) p = X3 at *
  generalize P.pow (1 / a) p = X4 at *
  generalize eD1 : a + b * (c * X1 + d * X2) ^ 2 = D1 at *
  generalize eD2 : 1 + b * (c * X1 + d * X2) ^ 2 * a⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingNondegenerate_holds_real : rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

end

end OSR.Rubi
