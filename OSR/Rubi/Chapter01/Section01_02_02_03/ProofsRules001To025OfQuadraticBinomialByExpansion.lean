module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.3 #11: rewriting as the same integral. -/
theorem rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.conditions
      rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.body rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.result
      rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_real : rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule005QuadraticBinomialPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #12: rewriting as the same integral. -/
theorem rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.conditions
      rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.body rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.result
      rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_real : rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_complex : rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule006QuadraticBinomialPowerTimesQuarticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #17: rewriting as the same integral. -/
theorem rubi01_02_02_03Rule022QuadraticBinomialPowerOverQuarticTrinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule022QuadraticBinomialPowerOverQuarticTrinomialUnevaluated.conditions
      rubi01_02_02_03Rule022QuadraticBinomialPowerOverQuarticTrinomialUnevaluated.body rubi01_02_02_03Rule022QuadraticBinomialPowerOverQuarticTrinomialUnevaluated.result
      rubi01_02_02_03Rule022QuadraticBinomialPowerOverQuarticTrinomialUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule022QuadraticBinomialPowerOverQuarticTrinomialUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_03Rule022QuadraticBinomialPowerOverQuarticTrinomialUnevaluated_holds_real : rubi01_02_02_03Rule022QuadraticBinomialPowerOverQuarticTrinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule022QuadraticBinomialPowerOverQuarticTrinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule022QuadraticBinomialPowerOverQuarticTrinomialUnevaluated_holds_complex : rubi01_02_02_03Rule022QuadraticBinomialPowerOverQuarticTrinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule022QuadraticBinomialPowerOverQuarticTrinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #18: rewriting as the same integral. -/
theorem rubi01_02_02_03Rule023QuadraticBinomialPowerOverQuarticBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule023QuadraticBinomialPowerOverQuarticBinomialUnevaluated.conditions
      rubi01_02_02_03Rule023QuadraticBinomialPowerOverQuarticBinomialUnevaluated.body rubi01_02_02_03Rule023QuadraticBinomialPowerOverQuarticBinomialUnevaluated.result
      rubi01_02_02_03Rule023QuadraticBinomialPowerOverQuarticBinomialUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule023QuadraticBinomialPowerOverQuarticBinomialUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_03Rule023QuadraticBinomialPowerOverQuarticBinomialUnevaluated_holds_real : rubi01_02_02_03Rule023QuadraticBinomialPowerOverQuarticBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule023QuadraticBinomialPowerOverQuarticBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_03Rule023QuadraticBinomialPowerOverQuarticBinomialUnevaluated_holds_complex : rubi01_02_02_03Rule023QuadraticBinomialPowerOverQuarticBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule023QuadraticBinomialPowerOverQuarticBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.2.3 #19: splitting into two integrals. -/
theorem rubi01_02_02_03Rule024QuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule024QuadraticBinomialPowerOverQuarticTrinomialExpansion.conditions
      rubi01_02_02_03Rule024QuadraticBinomialPowerOverQuarticTrinomialExpansion.body rubi01_02_02_03Rule024QuadraticBinomialPowerOverQuarticTrinomialExpansion.result
      rubi01_02_02_03Rule024QuadraticBinomialPowerOverQuarticTrinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule024QuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_02_03Rule024QuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_real : rubi01_02_02_03Rule024QuadraticBinomialPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule024QuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_03Rule024QuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_complex : rubi01_02_02_03Rule024QuadraticBinomialPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule024QuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.2.2.3 #20: splitting into two integrals. -/
theorem rubi01_02_02_03Rule025QuadraticBinomialPowerOverQuarticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule025QuadraticBinomialPowerOverQuarticBinomialExpansion.conditions
      rubi01_02_02_03Rule025QuadraticBinomialPowerOverQuarticBinomialExpansion.body rubi01_02_02_03Rule025QuadraticBinomialPowerOverQuarticBinomialExpansion.result
      rubi01_02_02_03Rule025QuadraticBinomialPowerOverQuarticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule025QuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, -, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_02_02_03Rule025QuadraticBinomialPowerOverQuarticBinomialExpansion_holds_real : rubi01_02_02_03Rule025QuadraticBinomialPowerOverQuarticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule025QuadraticBinomialPowerOverQuarticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_03Rule025QuadraticBinomialPowerOverQuarticBinomialExpansion_holds_complex : rubi01_02_02_03Rule025QuadraticBinomialPowerOverQuarticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule025QuadraticBinomialPowerOverQuarticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion.conditions rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion.body rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion.result rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have h1 : I.rootDefined (2 * d * e⁻¹ + -1 * b * c⁻¹) 2 := by tauto
  have hc0 : c ≠ 0 := by tauto
  have he0 : e ≠ 0 := by tauto
  have hE : c * d ^ 2 + -1 * a * e ^ 2 = 0 := by tauto
  have hT : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by tauto
  have hs1 := L.root_sq _ h1
  generalize I.root (2 * d * e⁻¹ + -1 * b * c⁻¹) 2 = q at *
  obtain ⟨y, rfl⟩ : ∃ y, d = y * e := ⟨d * e⁻¹, by field_simp⟩
  have hs2 : c * q ^ 2 = 2 * c * y - b := by rw [hs1]; field_simp; ring
  have hE2 : a = c * y ^ 2 := by
    have h2 : e ^ 2 * (a - c * y ^ 2) = 0 := by linear_combination -hE
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 he0))
  have hy : y * e * e⁻¹ = y := by field_simp
  have hy1 : c * (y * e) * e⁻¹ = c * y := by field_simp
  simp only [hy, hy1] at hF ⊢
  have hf : c⁻¹ * (a + b * x ^ 2 + c * x ^ 4) = (y + q * x + x ^ 2) * (y + -1 * q * x + x ^ 2) := by
    rw [hE2]
    linear_combination c⁻¹ * x ^ 2 * hs2 + (y ^ 2 + 2 * y * x ^ 2 + x ^ 4 - q ^ 2 * x ^ 2) * inv_mul_cancel₀ hc0
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero (inv_ne_zero hc0) hT)
  have hv' : a + b * x ^ 2 + c * x ^ 4 = c * ((y + q * x + x ^ 2) * (y + -1 * q * x + x ^ 2)) := by rw [← hf]; field_simp
  have h2c := mul_ne_zero two_ne_zero hc0
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hv']
  clear hc hv hF hf hv' hs1 hs2 h1 hT hE hE2 hy hy1 h2c
  generalize e1 : y + q * x + x ^ 2 = D1 at *
  generalize e2 : y + -1 * q * x + x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion.heads rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion.heads rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule013QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion.conditions rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion.body rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion.result rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  have h1 : I.rootDefined (2 * d * e⁻¹) 2 := by tauto
  have hc0 : c ≠ 0 := by tauto
  have he0 : e ≠ 0 := by tauto
  have hE : c * d ^ 2 + -1 * a * e ^ 2 = 0 := by tauto
  have hT : a + c * x ^ 4 ≠ 0 := by tauto
  have hs1 := L.root_sq _ h1
  generalize I.root (2 * d * e⁻¹) 2 = q at *
  obtain ⟨y, rfl⟩ : ∃ y, d = y * e := ⟨d * e⁻¹, by field_simp⟩
  have hs2 : q ^ 2 = 2 * y := by rw [hs1]; field_simp
  have hE2 : a = c * y ^ 2 := by
    have h2 : e ^ 2 * (a - c * y ^ 2) = 0 := by linear_combination -hE
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 he0))
  have hy : y * e * e⁻¹ = y := by field_simp
  have hy1 : c * (y * e) * e⁻¹ = c * y := by field_simp
  simp only [hy, hy1] at hF ⊢
  have hf : c⁻¹ * (a + c * x ^ 4) = (y + q * x + x ^ 2) * (y + -1 * q * x + x ^ 2) := by
    rw [hE2]
    linear_combination x ^ 2 * hs2 + (y ^ 2 + x ^ 4) * inv_mul_cancel₀ hc0
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero (inv_ne_zero hc0) hT)
  have hv' : a + c * x ^ 4 = c * ((y + q * x + x ^ 2) * (y + -1 * q * x + x ^ 2)) := by rw [← hf]; field_simp
  have h2c := mul_ne_zero two_ne_zero hc0
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hv']
  clear hc hv hF hf hv' hs1 hs2 h1 hT hE hE2 hy hy1 h2c
  generalize e1 : y + q * x + x ^ 2 = D1 at *
  generalize e2 : y + -1 * q * x + x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion.heads rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion.heads rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule014QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion.conditions rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion.body rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion.result rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨⟨⟨he, h1⟩, hr⟩, h⟩ := hc
  have e1 := L.root_sq _ h1
  generalize I.root (-2 * d * e⁻¹) 2 = r at *
  obtain ⟨s, rfl⟩ : ∃ s, d = s * e := ⟨d * e⁻¹, by field_simp⟩
  have e1 : r ^ 2 = -2 * s := by rw [e1]; field_simp
  have ha : a = c * s ^ 2 := by
    have h2 : e ^ 2 * (a - c * s ^ 2) = 0 := by linear_combination -h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 he))
  have es : s * e * e⁻¹ = s := by field_simp
  simp only [es]
  have hD : a + c * x ^ 4 =
      c * ((s + r * x + -1 * x ^ 2) * (s + -1 * r * x + -1 * x ^ 2)) := by
    rw [ha]; linear_combination c * x ^ 2 * e1
  rw [hD] at hF ⊢
  have hc0 := left_ne_zero_of_mul hF
  obtain ⟨hP, hM⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have h0 : ¬2 * c * r = 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr
  refine ⟨⟨⟨⟨he, h1⟩, ⟨he, he, h1⟩, hP⟩, ⟨he, h1⟩, ⟨he, he, h1⟩, hM⟩,
    ⟨⟨⟨he, h1⟩, h0⟩, ⟨he, h1⟩, h0⟩, ?_⟩
  obtain ⟨A, hA⟩ : ∃ A, A = s + r * x + -1 * x ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = s + -1 * r * x + -1 * x ^ 2 := ⟨_, rfl⟩
  rw [← hA] at hP ⊢
  rw [← hB] at hM ⊢
  field_simp
  rw [hA, hB]
  ring

theorem rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion_holds_real : rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion_holds_off_all_cuts : rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_03Rule017QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion.conditions rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion.body rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion.result rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨h1, hr⟩ := hc
  have e1 := L.root_sq _ h1
  generalize I.root (-1 * a * c) 2 = r at *
  have hc0 : c ≠ 0 := fun h => pow_ne_zero 2 hr (by rw [e1, h]; ring)
  have hD : c * (a + c * x ^ 4) = (-1 * r + c * x ^ 2) * (r + c * x ^ 2) := by
    linear_combination e1
  obtain ⟨hM, hP⟩ := mul_ne_zero_iff.1 (hD ▸ mul_ne_zero hc0 hF)
  have h2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have h3 := mul_ne_zero h2 hr
  refine ⟨by tauto, by tauto, ?_⟩
  have hi : (a + c * x ^ 4)⁻¹ = c * ((-1 * r + c * x ^ 2)⁻¹ * (r + c * x ^ 2)⁻¹) := by
    rw [← mul_inv, ← hD]; field_simp
  rw [hi]
  obtain ⟨A, hA⟩ : ∃ A, A = r + c * x ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = -1 * r + c * x ^ 2 := ⟨_, rfl⟩
  rw [← hA] at hP ⊢
  rw [← hB] at hM ⊢
  field_simp
  rw [hA, hB]
  ring

theorem rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion_holds_real : rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion_holds_off_all_cuts : rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_03Rule019QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion.conditions rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion.body rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion.result rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  have h1 : I.rootDefined (a * c) 2 := by tauto
  have hc0 : c ≠ 0 := by tauto
  have ha : a ≠ 0 := by tauto
  have hT : a + c * x ^ 4 ≠ 0 := by tauto
  have hs1 := L.root_sq _ h1
  have hd1 := mul_ne_zero (mul_ne_zero two_ne_zero ha) hc0
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.root (a * c) 2 = q at *
  have hs2 : (d * q + a * e) * (q + c * x ^ 2) + (d * q + -1 * a * e) * (q + -1 * c * x ^ 2) =
      2 * a * c * (d + e * x ^ 2) := by
    linear_combination 2 * d * hs1
  have hs3 : (d + e * x ^ 2) = (2 * a * c)⁻¹ * ((d * q + a * e) * (q + c * x ^ 2) +
      (d * q + -1 * a * e) * (q + -1 * c * x ^ 2)) := by
    rw [hs2]; field_simp
  rw [hs3]
  ring

theorem rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion.heads rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion.heads rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule020QuadraticBinomialOverQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule001QuadraticBinomialOverQuarticToThreeFourthsReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule001QuadraticBinomialOverQuarticToThreeFourthsReduction.conditions rubi01_02_02_03Rule001QuadraticBinomialOverQuarticToThreeFourthsReduction.body rubi01_02_02_03Rule001QuadraticBinomialOverQuarticToThreeFourthsReduction.result rubi01_02_02_03Rule001QuadraticBinomialOverQuarticToThreeFourthsReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule001QuadraticBinomialOverQuarticToThreeFourthsReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule001QuadraticBinomialOverQuarticToThreeFourthsReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := 1 * 4⁻¹) (r := (P.pow (b * x ^ 2 + c
      * x ^ 4) (3 * 4⁻¹))⁻¹ * (b * x ^ 2 + c * x ^ 4)) (-1) 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := 1 * 4⁻¹ + -1) (r := (P.pow (b
      * x ^ 2 + c * x ^ 4) (3 * 4⁻¹))⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H5)
      (by linear_combination (x * (b + c * x ^ 2)) * h)
  have hn2 : x ^ 2 ≠ 0 := by
    rw [show x ^ 2 = x ^ 2 by ring]
    exact pow_ne_zero _ hn1
  have hn3 : b * c * x ≠ 0 := by
    rw [show b * c * x = b * c * x by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H4)) (hn1)
  refine ⟨⟨Or.inr hp1.1, hn2⟩, ⟨⟨Or.inr hp1.1, hn3⟩, H4⟩, ?_⟩
  generalize P.pow (b * x ^ 2 + c * x ^ 4) (3 * 4⁻¹) = X1 at *
  field_simp
  ring

theorem rubi01_02_02_03Rule001QuadraticBinomialOverQuarticToThreeFourthsReduction_holds_real : rubi01_02_02_03Rule001QuadraticBinomialOverQuarticToThreeFourthsReduction.HoldsForAllExponents .real := rubi01_02_02_03Rule001QuadraticBinomialOverQuarticToThreeFourthsReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule001QuadraticBinomialOverQuarticToThreeFourthsReduction_holds_complex : rubi01_02_02_03Rule001QuadraticBinomialOverQuarticToThreeFourthsReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule001QuadraticBinomialOverQuarticToThreeFourthsReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction.conditions rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction.body rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction.result rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  have hp1 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (b * x ^ 2 + c
      * x ^ 4) p * (b * x ^ 2 + c * x ^ 4)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (b * x ^ 2 + c
      * x ^ 4) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF)
      (by linear_combination (x * (b + c * x ^ 2)) * h)
  have hn2 : c * (4 * p + 3) * x ≠ 0 := by
    rw [show c * (4 * p + 3) * x = c * x * (4 * p + 3) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (hn1)) (H1)
  refine ⟨hF, ⟨⟨hp1.1, hn2⟩, mul_ne_zero (H6) (H1)⟩, ?_⟩
  generalize P.pow (b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize eD1 : 4 * p + 3 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction_holds_real : rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction.HoldsForAllExponents .real := rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction_holds_complex : rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansion.conditions rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansion.body rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansion.result rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, hq1, Hg1, H2, H3, H4, H5, H6⟩ := hc
  have hq_1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ^ 2 = (-1) * 4 * a * c + b ^ 2 := by
    rw [L.root_sq _ ((L.root_of_pos _ Hg1).1)]; ring
  have hn1 : 4 * c * (a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by
    rw [show 4 * c * (a + b * x ^ 2 + c * x ^ 4) = 4 * c * (a + b * x ^ 2 + c * x ^ 4) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hF)
  have hn2 : b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn3 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2)
        * (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hn4 : b + 2 * c * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn1 (by
    linear_combination (b + 2 * c * x ^ 2 - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1 * hq_1)
  have hn5 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2 = (1 / 2) * (b + 2 * c
        * x ^ 2 + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn4)
  have hn6 : 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 = 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero (L.root_of_pos _ Hg1).1 H1))
  refine ⟨⟨⟨(L.root_of_pos _ Hg1).1, hn3⟩, (L.root_of_pos _ Hg1).1, hn5⟩,
      ⟨⟨(L.root_of_pos _ Hg1).1, hn6⟩, (L.root_of_pos _ Hg1).1, hn6⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 H1)
  have hs1 := L.root_sq _ ((L.root_of_pos _ Hg1).1)
  have hn7 : ((-1) * 4 * c) ≠ 0 := by
    rw [show ((-1) * 4 * c) = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H6)
  have hd1 : ((-1) * 4 * c) ≠ 0 := hn7
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X1 at *
  obtain rfl : a = (-b ^ 2 + X1 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H4).1
  generalize eD1 : b * 2⁻¹ + -1 * X1 * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X1 * 2⁻¹ + c * x ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X1 ^ 2) / ((-1) * 4 * c) + b * x ^ 2 + c * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansion_holds_real : rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansion_holds_complex : rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule015QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.2.3 #63, with -2 d e^(-1) - b c^(-1) ≥ 0. -/
def rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:63"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "x"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.var "x"))) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.app2 .mul (.int 2) (.var "x"))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2))) (.var "x"))) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["d", "e", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .ge (.int 0) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 0)]
  priority := 202297
  description := "RUBI 1.2.2.3 #63"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:63" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m#63"

theorem rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate.conditions rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate.body rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate.result rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, hq1, -, H2, H3, H4, H5, H6, ⟨H7, H8⟩, Hg1⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : c = a * e ^ 2 / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hq_1 : (a * e ^ 2) * I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 ^ 2 = (-1)
      * 2 * a * d * e - b * d ^ 2 := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)]; field_simp; ring
  have hn2 : a * d ^ 2 + a * e ^ 2 * x ^ 4 + b * d ^ 2 * x ^ 2 ≠ 0 := fun h => hF (by
    rw [show a + b * x ^ 2 + a * e ^ 2 / d ^ 2 * x ^ 4 = (a * d ^ 2 + a * e ^ 2 * x ^ 4 + b
        * d ^ 2 * x ^ 2) * (1 / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hn3 : e ^ 2 * (a * d ^ 2 + a * e ^ 2 * x ^ 4 + b * d ^ 2 * x ^ 2) ≠ 0 := by
    rw [show e ^ 2 * (a * d ^ 2 + a * e ^ 2 * x ^ 4 + b * d ^ 2 * x ^ 2) = e ^ 2 * (a * d ^ 2 + a
        * e ^ 2 * x ^ 4 + b * d ^ 2 * x ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero _ H3) (hn2)
  have hn4 : -d + e * x ^ 2 - e * x * I.root (-2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (a * e ^ 2 * (-d + e * x ^ 2 + e * x * I.root (-2 * d * e⁻¹ + -1 * b * (a
        * e ^ 2 / d ^ 2)⁻¹) 2)) * h + (e ^ 2 * x ^ 2) * hq_1)
  have hn5 : d * e⁻¹ + I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 * x + -1
      * x ^ 2 ≠ 0 := by
    rw [show d * e⁻¹ + I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 * x + -1
        * x ^ 2 = ((-1) * (-d + e * x ^ 2 - e * x * I.root (-2 * d * e⁻¹ + -1 * b * (a
        * e ^ 2 / d ^ 2)⁻¹) 2)) / (e) by (generalize I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (by norm_num) (hn4)) (H3)
  have hn6 : -d + e * x ^ 2 + e * x * I.root (-2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 ≠ 0 := fun h => hn3 (by
    linear_combination (a * e ^ 2 * (-d + e * x ^ 2 - e * x * I.root (-2 * d * e⁻¹ + -1 * b * (a
        * e ^ 2 / d ^ 2)⁻¹) 2)) * h + (e ^ 2 * x ^ 2) * hq_1)
  have hn7 : d * e⁻¹ + -1 * I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 * x + -1
      * x ^ 2 ≠ 0 := by
    rw [show d * e⁻¹ + -1 * I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 * x + -1
        * x ^ 2 = ((-1) * (-d + e * x ^ 2 + e * x * I.root (-2 * d * e⁻¹ + -1 * b * (a
        * e ^ 2 / d ^ 2)⁻¹) 2)) / (e) by (generalize I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (by norm_num) (hn6)) (H3)
  have hn8 : 2 * a * e + b * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -1 * 4 * a * (a * e ^ 2 / d ^ 2) = (2 * a * e + b * d) * (((-1) * 2 * a
        * e + b * d) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hn9 : -2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹ ≠ 0 := by
    rw [show -2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹ = ((-1) * d * (2 * a * e + b
        * d)) / (a * e ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn8)) (mul_ne_zero (H4) (pow_ne_zero _ H3))
  have hn10 : 2 * (a * e ^ 2 / d ^ 2) * I.root (-2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 ≠ 0 := by
    rw [show 2 * (a * e ^ 2 / d ^ 2) * I.root (-2 * d * e⁻¹ + -1 * b * (a
        * e ^ 2 / d ^ 2)⁻¹) 2 = (2 * a * I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2
        * e ^ 2) / (d ^ 2) by (generalize I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X1 at *; field_simp)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) hn9))) (pow_ne_zero _ H3)) (pow_ne_zero _ H2)
  refine ⟨⟨⟨⟨⟨H3, H6⟩, (L.rootDefined_of_nonneg _ Hg1)⟩, ⟨H3, ⟨H3, H6⟩, (L.rootDefined_of_nonneg _ Hg1)⟩, hn5⟩,
      ⟨⟨H3, H6⟩, (L.rootDefined_of_nonneg _ Hg1)⟩, ⟨H3, ⟨H3, H6⟩, (L.rootDefined_of_nonneg _ Hg1)⟩, hn7⟩, ⟨⟨⟨⟨H3,
      H6⟩, (L.rootDefined_of_nonneg _ Hg1)⟩, hn10⟩, ⟨⟨H3, H6⟩, (L.rootDefined_of_nonneg _ Hg1)⟩, hn10⟩, ?_⟩
  have hx1 : I.root (-2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) hn9)
  have hs1 : (a * e ^ 2) * I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 ^ 2 = -(d
      * (2 * a * e + b * d)) := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)]; field_simp; ring
  have hn11 : -d ^ 2 ≠ 0 := by
    rw [show -d ^ 2 = (-1) * d ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hd1 : -d ^ 2 ≠ 0 := hn11
  generalize I.root (-2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X1 at *
  obtain rfl : b = (2 * a * d * e + a * e ^ 2
      * X1 ^ 2) / -d ^ 2 := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H5).1
  generalize eD1 : d * e⁻¹ + X1 * x + -1 * x ^ 2 = D1 at *
  generalize eD2 : d * e⁻¹ + -1 * X1 * x + -1 * x ^ 2 = D2 at *
  generalize eD3 : a + (2 * a * d * e + a * e ^ 2 * X1 ^ 2) / -d ^ 2 * x ^ 2 + a * e ^ 2 / d ^ 2
      * x ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule016QuadraticBinomialOverQuarticTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion.conditions rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion.body rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion.result rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hc0, hr, hq⟩ := hc
  have hs1 := L.root_sq _ hr
  have hf : (b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2) *
      (b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2) =
        c * (a + b * x ^ 2 + c * x ^ 4) := by
    linear_combination -(4⁻¹ : 𝕜) * hs1
  have hf0 := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero hc0 hF)
  have h2q := mul_ne_zero two_ne_zero hq
  refine ⟨⟨⟨hr, hf0.1⟩, hr, hf0.2⟩, ⟨⟨hr, h2q⟩, hr, h2q⟩, ?_⟩
  have hv : a + b * x ^ 2 + c * x ^ 4 = c⁻¹ * ((b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 *
      2⁻¹ + c * x ^ 2) * (b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ 2)) := by
    rw [hf]; field_simp
  rw [hv]
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  obtain ⟨hf1, hf2⟩ := hf0
  clear hf hv hs1 h2q hF
  generalize e1 : b * 2⁻¹ + -1 * q * 2⁻¹ + c * x ^ 2 = D1 at *
  generalize e2 : b * 2⁻¹ + q * 2⁻¹ + c * x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  field_simp
  ring

theorem rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion_holds_real : rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_03Rule018QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion.conditions rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion.body rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion.result rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨⟨⟨hc0, h1⟩, hq0⟩, ⟨-, h2⟩, hr0⟩ := hc
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  generalize hqv : I.root (a * c⁻¹) 2 = q at *
  generalize hrv : I.root (2 * q + -1 * b * c⁻¹) 2 = r at *
  have e3 : c * q ^ 2 = a := by rw [hs1]; field_simp
  have e4 : c * r ^ 2 = 2 * c * q - b := by rw [hs2]; field_simp; ring
  have hf : a + b * x ^ 2 + c * x ^ 4 = c * ((q + -1 * r * x + x ^ 2) * (q + r * x + x ^ 2)) := by
    linear_combination -e3 + x ^ 2 * e4
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk : 2 * c * q * r ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc0) hq0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 e3 e4 hF hqv hrv h1 h2 hk
  generalize e1 : q + -1 * r * x + x ^ 2 = D1 at *
  generalize e2 : q + r * x + x ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion_holds_real : rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion_holds_off_all_cuts : rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_03Rule021QuadraticBinomialOverQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
