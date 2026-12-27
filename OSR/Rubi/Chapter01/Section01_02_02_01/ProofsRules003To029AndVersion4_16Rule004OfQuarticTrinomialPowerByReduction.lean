module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules002To042AndVersion4_16Rules001To004
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules002To003OfTrinomialPowerByRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules004To005OfFunctionAndBinomialPowerByRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules011To012ByRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules021To028OfQuarticPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules029To033AndVersion4_16Rules003To004 -- shake: keep (proof discovery)
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.conditions rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.body rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.result rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.integrals := by
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul
      (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by
      simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting]))
  have hp := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.int (.var "p")) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting]))
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting]))
  have hn := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by
      simp [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting]))
  simp only [rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hq hp h0 hn hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p,
      env "u" = u at *
  obtain ⟨k, rfl⟩ := hp
  subst hn
  obtain ⟨⟨h1, h3⟩, h2⟩ := hF
  have hz := (L.alg.mul_int _ _ 2 h1).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hz
  rw [hz] at h2 ⊢
  generalize P.pow x n = y at *
  have e : a + b * y + c * y ^ (2 : ℤ) = c⁻¹ * (b * 2⁻¹ + c * y) ^ 2 := by
    field_simp; norm_cast; linear_combination -hq
  have h4 := L.pow.ne_zero _ _ h2
  rw [e] at h4
  have h5 : b * 2⁻¹ + c * y ≠ 0 := fun h => h4 (by rw [h]; simp)
  have h6 : P.pow (b * 2⁻¹ + c * y) (2 * k) = ((b * 2⁻¹ + c * y) ^ 2) ^ k := by
    rw [show (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int, zpow_mul]; norm_cast
  have h7 : P.powDefined (b * 2⁻¹ + c * y) (2 * k) :=
    L.pow.defined_of_eq_add_int k (L.pow.int_defined _ k h5) (by ring)
  have h8 := zpow_ne_zero k h0
  refine ⟨⟨L.pow.int_defined _ k h0, by rwa [L.pow.pow_int]⟩, ⟨h1, h7⟩, ?_, hasDerivAt_const _ _⟩
  rw [e, h6, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
  field_simp

theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_holds_real : rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts : rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.HoldsOffAllCuts .complex := rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_holds_complex : rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_01Rule003FunctionTimesTrinomialPowerRewriting_holds_off_all_cuts

theorem rubi01_02_02_01Rule029QuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule029QuarticTrinomialPowerReduction.conditions rubi01_02_02_01Rule029QuarticTrinomialPowerReduction.body rubi01_02_02_01Rule029QuarticTrinomialPowerReduction.result rubi01_02_02_01Rule029QuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_01Rule029QuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule029QuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
      forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
      Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, Hg1, ⟨k1, hi1⟩, H2, H3⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hp1 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 2 * (k1 : 𝕜) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k1 + 1 ≠ 0)
  have hn2 : 4 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ hF)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) = X1 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : 4 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_02_01Rule029QuarticTrinomialPowerReduction_holds_real : rubi01_02_02_01Rule029QuarticTrinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_02_01Rule029QuarticTrinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_01Rule029QuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_01Rule029QuarticTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_01Rule029QuarticTrinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.conditions rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.body rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.result
        rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
      true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
      Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, Hg1, k1, hi1⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  have hp1 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) * (a + b * x ^ 2 + c * x ^ 4)⁻¹) 1 (-1) hF rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hn1 : 2 * (k1 : 𝕜) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * k1 + 1 ≠ 0)
  have hn2 : 4 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨hp2.1, ⟨⟨hF, hn2⟩, hn2⟩, ?_⟩
  have hx1 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ hF)
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) ((k1 : 𝕜) / 2) = X1 at *
  generalize eD1 : a + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : 4 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction_holds_real : rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.HoldsForAllExponents .real := rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_01Version4_16Rule004QuarticTrinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
