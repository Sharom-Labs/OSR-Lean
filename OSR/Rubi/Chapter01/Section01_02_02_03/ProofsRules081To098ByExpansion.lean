module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules077To087OfOneOverProductOfQuadraticBinomialAndSqrtQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules088To114OfPowersOfQuadraticBinomialAndQuartic
public import OSR.Toolkit.ReductionFormula
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.3 #88: splitting into two integrals. -/
theorem rubi01_02_02_03Rule088QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule088QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions
      rubi01_02_02_03Rule088QuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule088QuarticTrinomialPowerOverQuadraticBinomialExpansion.result
      rubi01_02_02_03Rule088QuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule088QuarticTrinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_02_03Rule088QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule088QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule088QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_03Rule088QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule088QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule088QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

/-- 1.2.2.3 #89: splitting into two integrals. -/
theorem rubi01_02_02_03Rule089QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule089QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions
      rubi01_02_02_03Rule089QuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule089QuarticBinomialPowerOverQuadraticBinomialExpansion.result
      rubi01_02_02_03Rule089QuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule089QuarticBinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hi1, ho1, he1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize hz1 : a + c * t ^ 4 = z1 at *
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_02_02_03Rule089QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule089QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_02_03Rule089QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_03Rule089QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule089QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_03Rule089QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  have h1 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have ha : a ≠ 0 := by tauto
  have hk : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  obtain ⟨hD, hs⟩ : d + e * x ^ 2 ≠ 0 ∧ I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hDs := mul_ne_zero hD hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hs1 := L.root_sq _ h1
  clear hc hv hF h1
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1
  have hk1 : a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) ≠ 0 := fun h => hk (by linear_combination h)
  have hk2 := right_ne_zero_of_mul hk1
  have hk3 : a * q ^ 2 * d ^ 2 + -1 * a * e ^ 2 = a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) := by ring
  rw [hk3]
  clear hk hk1 hk3 hDs
  generalize I.root (a + b * x ^ 2 + a * q ^ 2 * x ^ 4) 2 = s at *
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : q ^ 2 * d ^ 2 + -1 * e ^ 2 = N at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule083OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  have h1 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have ha : a ≠ 0 := by tauto
  have hk : c * d ^ 2 + -1 * a * e ^ 2 ≠ 0 := by tauto
  obtain ⟨hD, hs⟩ : d + e * x ^ 2 ≠ 0 ∧ I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [← mul_ne_zero_iff]; tauto
  have hDs := mul_ne_zero hD hs
  refine ⟨by tauto, by tauto, ?_⟩
  have hs1 := L.root_sq _ h1
  clear hc hv hF h1
  generalize I.root (c * a⁻¹) 2 = q at *
  obtain rfl : c = a * q ^ 2 := by rw [hs1]; field_simp
  clear hs1
  have hk1 : a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) ≠ 0 := fun h => hk (by linear_combination h)
  have hk2 := right_ne_zero_of_mul hk1
  have hk3 : a * q ^ 2 * d ^ 2 + -1 * a * e ^ 2 = a * (q ^ 2 * d ^ 2 + -1 * e ^ 2) := by ring
  rw [hk3]
  clear hk hk1 hk3 hDs
  generalize I.root (a + a * q ^ 2 * x ^ 4) 2 = s at *
  generalize e1 : d + e * x ^ 2 = D at *
  generalize e2 : q ^ 2 * d ^ 2 + -1 * e ^ 2 = N at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule084OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule092QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule092QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule092QuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule092QuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule092QuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule092QuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, ⟨k1, hi1⟩, -, H3, -, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H9, H10⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H9 (by ring)
  have hz1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + b * x ^ 2 + c * x ^ 4) ^ (k1 - 1) = (a + b * x ^ 2 + c * x ^ 4) ^ k1 * (a + b
      * x ^ 2 + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + b * x ^ 2 + c * x ^ 4) 2 * ((a + b
      * x ^ 2 + c * x ^ 4) ^ k1 * (a + b * x ^ 2 + c * x ^ 4)⁻¹)) (k1 - 1) H9
      (by push_cast; ring) (by rw [hb1])
  have hn1 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H2 (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1) k1 (H2)
      (by ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, ])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H8 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H8)
      (by push_cast; ring) (hz2)
  have hz3 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ (-k1) = ((a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (e := -1
      * ((k1 : 𝕜) - 1 / 2) + -1 * 1 * 2⁻¹) (r := ((a * e ^ 2 - b * d * e + c
      * d ^ 2) ^ k1)⁻¹) (-k1) (H2)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = (a * e ^ 2 - b * d * e + c
          * d ^ 2) by ring, hz3])
  have hz4 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H8 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := -2 * ((k1 : 𝕜) - 1 / 2) + -1
      * 1) (r := ((e ^ k1) ^ 2)⁻¹) (-(2 * k1)) (H8)
      (by push_cast; ring) (hz4)
  have hz5 : (a + b * x ^ 2 + c * x ^ 4) ^ (-k1) = ((a + b * x ^ 2 + c
      * x ^ 4) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * x ^ 2 + c * x ^ 4) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a + b * x ^ 2 + c * x ^ 4) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz5)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + b * x ^ 2 + c * x ^ 4) 2 = I.root (a + b * x ^ 2 + c
        * x ^ 4) 2 * (d + e * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))) (H10)
  refine ⟨⟨⟨hr1, hn2⟩, hp1.1, ⟨hp4.1, hp5.1, hp6.1⟩, H10⟩, ⟨⟨hp2.1, hp3.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H8))⟩, hp2.1⟩, ?_⟩
  have hx1 : (a + b * x ^ 2 + c * x ^ 4) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H9))
  have hx2 : (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H8)
  have hx4 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))
  have hx5 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize (a + b * x ^ 2 + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 - b * d * e + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(b * x ^ 2) - c * x ^ 4 + X1 ^ 2) + b * x ^ 2 + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_03Rule092QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule092QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule092QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule092QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule092QuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule092QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule093QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule093QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule093QuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule093QuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule093QuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule093QuarticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨H1, ⟨k1, hi1⟩, -, H2, -, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain ⟨H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H7 (by ring)
  have hz1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c
      * x ^ 4)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (a + c * x ^ 4) ^ (k1 - 1) = (a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹ := hz1
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + c * x ^ 4) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (a + c
      * x ^ 4) 2 * ((a + c * x ^ 4) ^ k1 * (a + c * x ^ 4)⁻¹)) (k1 - 1) H7
      (by push_cast; ring) (by rw [hb1])
  have hn1 : a * e ^ 2 + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (a
      * e ^ 2 + c * d ^ 2) ^ k1) k1 (H1)
      (by ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, ])
  have hz2 : e ^ (2 * k1) = (e ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) H6 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := 2 * ((k1 : 𝕜) - 1 / 2) + 1) (r := (e ^ k1) ^ 2) (2 * k1) (H6)
      (by push_cast; ring) (hz2)
  have hz3 : (a * e ^ 2 + c * d ^ 2) ^ (-k1) = ((a * e ^ 2 + c
      * d ^ 2) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := c * d ^ 2 + a * e ^ 2) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a * e ^ 2 + c * d ^ 2) ^ k1)⁻¹) (-k1) (H1)
      (by push_cast; ring) (by
      rw [show c * d ^ 2 + a * e ^ 2 = (a * e ^ 2 + c * d ^ 2) by ring, hz3])
  have hz4 : e ^ (-(2 * k1)) = ((e ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e) (e := -2 * ((k1 : 𝕜) - 1 / 2) + -1
      * 1) (r := ((e ^ k1) ^ 2)⁻¹) (-(2 * k1)) (H6)
      (by push_cast; ring) (hz4)
  have hz5 : (a + c * x ^ 4) ^ (-k1) = ((a + c
      * x ^ 4) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + c * x ^ 4) (e := -1 * ((k1 : 𝕜) - 1 / 2) + -1 * 1
      * 2⁻¹) (r := ((a + c * x ^ 4) ^ k1)⁻¹) (-k1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz5)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 ≠ 0 := by
    rw [show (d + e * x ^ 2) * I.root (a + c * x ^ 4) 2 = I.root (a + c * x ^ 4) 2 * (d + e
        * x ^ 2) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))) (H8)
  refine ⟨⟨⟨hr1, hn2⟩, hp1.1, ⟨hp4.1, hp5.1, hp6.1⟩, H8⟩, ⟨⟨hp2.1, hp3.1,
      pow_ne_zero _ ((zpow_ne_zero k1 H6))⟩, hp2.1⟩, ?_⟩
  have hx1 : (a + c * x ^ 4) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H7))
  have hx2 : (a * e ^ 2 + c * d ^ 2) ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx3 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H6)
  have hx4 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx5 : a + c * x ^ 4 ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hs1 := L.root_sq _ hr1
  generalize I.root (a + c * x ^ 4) 2 = X1 at *
  generalize (a + c * x ^ 4) ^ k1 = X2 at *
  generalize (a * e ^ 2 + c * d ^ 2) ^ k1 = X3 at *
  generalize e ^ k1 = X4 at *
  obtain rfl : a = -(c * x ^ 4) + X1 ^ 2 := by linear_combination -hs1
  generalize eD1 : d + e * x ^ 2 = D1 at *
  generalize eD2 : (-(c * x ^ 4) + X1 ^ 2) + c * x ^ 4 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_03Rule093QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_03Rule093QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule093QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule093QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_03Rule093QuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule093QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.conditions rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.body rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.result rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨Hg1, H1, Hg2, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hn1 : I.root (a + b * x ^ 2 + c
      * x ^ 4) 2 ≠ 0 := fun h => H8 (by linear_combination (d + e * x ^ 2) * h)
  have hn3 : a * e ^ 2 - b * d * e + c * d ^ 2 ≠ 0 := fun h => H1 (by linear_combination h)
  have hn4 : 4 * c * (a * e ^ 2 - b * d * e + c * d ^ 2) ≠ 0 := by
    rw [show 4 * c * (a * e ^ 2 - b * d * e + c * d ^ 2) = 4 * c * (a * e ^ 2 - b * d * e + c
        * d ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn3)
  have hn5 : b * e - 2 * c * d - e * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn4 (by
    linear_combination (b * e - 2 * c * d + e * I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + e ^ 2
        * L.root_sq _ ((L.root_of_pos _ Hg1).1))
  have hn6 : 2 * c * d + -1 * e * (b + -1 * I.root (b ^ 2 + -1 * 4 * a
      * c) 2) ≠ 0 := fun h => hn5 (by linear_combination -h)
  refine ⟨⟨⟨H7, hn1⟩, (L.root_of_pos _ Hg1).1, H7, H8⟩, ⟨⟨(L.root_of_pos _ Hg1).1, hn6⟩,
      (L.root_of_pos _ Hg1).1, hn6⟩, ?_⟩
  have hn7 : d + e * x ^ 2 ≠ 0 := fun h => H8 (by linear_combination I.root (a + b * x ^ 2 + c * x ^ 4) 2 * h)
  have hn8 : d + e * x ^ 2 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  generalize eD1 : 2 * c * d + -1 * e * (b + -1 * X2) = D1 at *
  generalize eD2 : d + e * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_real : rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_complex : rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule081OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction_holds_of_laws [CharZero 𝕜] [CompleteSpace 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction.conditions rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction.body rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction.result rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, ⟨k1, rfl⟩, Ho1, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : (d + e * x ^ 2) ^ (k1 + 1) = (d + e * x ^ 2) ^ k1 * (d + e
      * x ^ 2) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜) + 1) (r := (d + e * x ^ 2) ^ k1
      * (d + e * x ^ 2)) (k1 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜) + 1 + -1) (r := (d + e
      * x ^ 2) ^ k1) k1 ((L.pow.ne_zero _ _ H8))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn2 : b ^ 2 - 4 * a * c ≠ 0 := fun h => hn1 (by linear_combination -h)
  have hn3 : a + b * x ^ 2 + c
      * x ^ 4 ≠ 0 := fun h => even_quartic_ne_zero_of_eventually_root_defined E (a := a) (b := b) (c := c) (t := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) H5 hn2
          (by linear_combination 1 * h)
  have hn4 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn6 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn7 : 2 * d * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * d * ((k1 : 𝕜) + 1) = 2 * d * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn6)
  refine ⟨⟨hp2.1, H9, (L.root_ne_zero H9 hn4)⟩, ⟨⟨⟨⟨hp2.1, H9⟩, hn7⟩, hn7⟩, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H9 hn4)
  have hn8 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hs1 := L.root_sq _ H9
  generalize (d + e * x ^ 2) ^ k1 = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction_holds_real : rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction.HoldsForAllExponents .real := rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction_holds_complex : rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction_holds_of_laws [CharZero 𝕜] [CompleteSpace 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (E : QuadraticRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction.conditions rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction.body rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction.result rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨H1, ⟨k1, rfl⟩, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hz1 : (d + e * x ^ 2) ^ (k1 + 1) = (d + e * x ^ 2) ^ k1 * (d + e
      * x ^ 2) := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H6) 1 1 (by ring)
          (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜) + 1) (r := (d + e * x ^ 2) ^ k1
      * (d + e * x ^ 2)) (k1 + 1) ((L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜) + 1 + -1) (r := (d + e
      * x ^ 2) ^ k1) k1 ((L.pow.ne_zero _ _ H6))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : 0 ^ 2 - 4 * a * c ≠ 0 := by
    rw [show 0 ^ 2 - 4 * a * c = (-4) * a * c by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (H5)
  have hn2 : a + c * x ^ 4 ≠ 0 := fun h => even_quartic_ne_zero_of_eventually_root_defined E (a := a) (b := 0) (c := c) (t := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2) H4 hn1
          (by linear_combination 1 * h)
  have hn3 : a + c * x ^ 4 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn5 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn6 : 2 * d * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show 2 * d * ((k1 : 𝕜) + 1) = 2 * d * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn5)
  refine ⟨⟨hp2.1, H7, (L.root_ne_zero H7 hn3)⟩, ⟨⟨⟨⟨hp2.1, H7⟩, hn6⟩, hn6⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H7 hn3)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  generalize (d + e * x ^ 2) ^ k1 = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction_holds_real : rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction.HoldsForAllExponents .real := rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction_holds_complex : rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction_holds_of_laws InterpretationLaws.complex .complex .complex

end

end OSR.Rubi

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.conditions rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.body rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.result rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  obtain ⟨hr, hD⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨hp, hs⟩ := mul_ne_zero_iff.1 h2
  refine ⟨⟨⟨h1, hs⟩, hr, h1, h2⟩, ⟨⟨hr, hD⟩, hr, hD⟩, ?_⟩
  generalize I.root (a + c * x ^ 4) 2 = s at *
  generalize I.root (-1 * a * c) 2 = q at *
  field_simp
  ring

theorem rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_real : rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsForAllExponents .real := rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_off_all_cuts : rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion.HoldsOffAllCuts .complex := rubi01_02_02_03Rule082OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + b * x ^ 2 + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp0 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hp1 (e := -2 * p) (by ring)
  obtain ⟨ho2, hw2⟩ := L.pow_neg_eq_inv_pow hT1 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  have hd0 : P.pow (e) (2 * p) * (I.root (c * a⁻¹) 2 * d + -1 * e) ≠ 0 := (mul_ne_zero hz1 hf0)
  have hd1 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := hf0
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1, hw2, hT2]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + -1 * b * d * e + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + b * x ^ 2 + c * x ^ 4) p = W at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : q0 * d + -1 * e = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule090QuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion.conditions rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion.body rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion.result rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "a" = a, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  have hT : P.powDefined (a + c * x ^ 4) p := by tauto
  have hn : ¬∃ k : ℤ, p = k := by tauto
  have hD : d + e * x ^ 2 ≠ 0 := by tauto
  have hr0 : I.rootDefined (c * a⁻¹) 2 := by tauto
  have hp0 : P.powDefined (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) := by tauto
  have hp1 : P.powDefined (e) (2 * p) := by tauto
  have hf0 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := by tauto
  have hz0 := L.alg.ne_zero _ _ hp0
  have hz1 := L.alg.ne_zero _ _ hp1
  obtain ⟨hTr, hs, hT1, hT2⟩ := L.pow_add_half_eq_mul_sqrt H hT hn
  have hTz := L.alg.ne_zero _ _ hT
  have hDs := mul_ne_zero hD hs
  obtain ⟨ho0, hw0⟩ := L.pow_neg_eq_inv_pow hp0 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  obtain ⟨ho1, hw1⟩ := L.pow_neg_eq_inv_pow hp1 (e := -2 * p) (by ring)
  obtain ⟨ho2, hw2⟩ := L.pow_neg_eq_inv_pow hT1 (e := -1 * p + -1 * 1 * 2⁻¹) (by ring)
  have hd0 : P.pow (e) (2 * p) * (I.root (c * a⁻¹) 2 * d + -1 * e) ≠ 0 := (mul_ne_zero hz1 hf0)
  have hd1 : I.root (c * a⁻¹) 2 * d + -1 * e ≠ 0 := hf0
  refine ⟨by tauto, by tauto, ?_⟩
  rw [hw0, hw1, hw2, hT2]
  clear hc hv hF
  generalize P.pow (c * d ^ 2 + a * e ^ 2) (p + 1 * 2⁻¹) = y0 at *
  generalize P.pow (e) (2 * p) = y1 at *
  generalize P.pow (a + c * x ^ 4) p = W at *
  generalize I.root (a + c * x ^ 4) 2 = s at *
  generalize I.root (c * a⁻¹) 2 = q0 at *
  generalize d + e * x ^ 2 = D at *
  generalize e1 : q0 * d + -1 * e = Z at *
  field_simp
  subst e1
  ring

theorem rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion.heads rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion.heads], fun E _ =>
    rubi01_02_02_03Rule091QuarticBinomialPowerOverQuadraticBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end


section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use the absolute values only in the two new factor radicands. -/
def rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteValueForm : CalculusRule := { rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1)))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1)))))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))) (.int 2))) (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  description := "Rubi 4.17.3.0 1.2.2.3 #87, with absolute values" }

def rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = c = 1`, `d = e = 1`, near `x = 2`. -/
theorem rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAbsoluteValueForm, rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting] at hc ⊢
  read_real at hc ⊢
  simp only [show ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) from fun z => Real.rpow_natCast z 2,
    show ∀ z : ℝ, z ^ (4 : ℝ) = z ^ (4 : ℕ) from fun z => Real.rpow_natCast z 4] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc ⊢
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hD : 0 ≤ b ^ 2 + -1 * 4 * a * c := by assumption
  have hq := Real.sq_sqrt hD
  generalize √(b ^ 2 + -1 * 4 * a * c) = q at *
  obtain ⟨n1, n2, fac⟩ := quartic_unit_factors a0 c0 hq
  refine ⟨(√|a|)⁻¹, .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have hR : √(a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by first | assumption | (apply right_ne_zero_of_mul; assumption)
  have hT := Real.sqrt_ne_zero'.1 hR
  have hn : d + e * x ^ 2 ≠ 0 := left_ne_zero_of_mul (by assumption)
  obtain ⟨p1, p2, hK⟩ := sqrt_abs_mul_sqrt_abs_mul_inv_sqrt_of_pos (fac x) hT
  have r1 := (Real.sqrt_pos.2 p1).ne'
  have r2 := (Real.sqrt_pos.2 p2).ne'
  have p1 := p1.le
  have p2 := p2.le
  refine ⟨?_, ?_, hK, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto)
  · rw [← hK]
    have hcancel : √|1 + 2 * c * x ^ 2 * (b + -1 * q)⁻¹| * √|1 + 2 * c * x ^ 2 * (b + q)⁻¹| * (√(a + b * x ^ 2 + c * x ^ 4))⁻¹ * (√|1 + 2 * c * x ^ 2 * (b + -1 * q)⁻¹| * √|1 + 2 * c * x ^ 2 * (b + q)⁻¹|)⁻¹ = (√(a + b * x ^ 2 + c * x ^ 4))⁻¹ := by
      rw [mul_comm _ (√(a + b * x ^ 2 + c * x ^ 4))⁻¹, mul_assoc, mul_inv_cancel₀ (mul_ne_zero r1 r2), mul_one]
    simp only [mul_inv] at hcancel ⊢
    have heq := congrArg (fun z : ℝ => ((d + e * x ^ 2)⁻¹) * z) hcancel
    linear_combination heq

/-- Use the absolute values only in the two new factor radicands. -/
def rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm : CalculusRule := { rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1)))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1)))))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))) (.int 2))) (.int (-1)))))]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  description := "Rubi 4.17.3.0 1.2.2.3 #101, with absolute values" }

def rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = c = 1`, `d = e = 1`, near `x = 2`. -/
theorem rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAbsoluteValueForm, rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewriting] at hc ⊢
  read_real at hc ⊢
  simp only [show ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) from fun z => Real.rpow_natCast z 2,
    show ∀ z : ℝ, z ^ (4 : ℝ) = z ^ (4 : ℕ) from fun z => Real.rpow_natCast z 4] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc ⊢
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hD : 0 ≤ b ^ 2 + -1 * 4 * a * c := by assumption
  have hq := Real.sq_sqrt hD
  generalize √(b ^ 2 + -1 * 4 * a * c) = q at *
  obtain ⟨n1, n2, fac⟩ := quartic_unit_factors a0 c0 hq
  refine ⟨(√|a|)⁻¹, .of_forall fun x hF => ?_⟩
  casesm* _ ∧ _
  have hR : √(a + b * x ^ 2 + c * x ^ 4) ≠ 0 := by first | assumption | (apply right_ne_zero_of_mul; assumption)
  have hT := Real.sqrt_ne_zero'.1 hR
  obtain ⟨p1, p2, hK⟩ := sqrt_abs_mul_sqrt_abs_mul_inv_sqrt_of_pos (fac x) hT
  have r1 := (Real.sqrt_pos.2 p1).ne'
  have r2 := (Real.sqrt_pos.2 p2).ne'
  have p1 := p1.le
  have p2 := p2.le
  refine ⟨?_, ?_, hK, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or]; tauto)
  · rw [← hK]
    have hcancel : √|1 + 2 * c * x ^ 2 * (b + -1 * q)⁻¹| * √|1 + 2 * c * x ^ 2 * (b + q)⁻¹| * (√(a + b * x ^ 2 + c * x ^ 4))⁻¹ * (√|1 + 2 * c * x ^ 2 * (b + -1 * q)⁻¹| * √|1 + 2 * c * x ^ 2 * (b + q)⁻¹|)⁻¹ = (√(a + b * x ^ 2 + c * x ^ 4))⁻¹ := by
      rw [mul_comm _ (√(a + b * x ^ 2 + c * x ^ 4))⁻¹, mul_assoc, mul_inv_cancel₀ (mul_ne_zero r1 r2), mul_one]
    simp only [mul_inv] at hcancel ⊢
    have heq := congrArg (fun z : ℝ => (√(d + e * x ^ 2)) * z) hcancel
    linear_combination heq

/-- Keep the printed formula and avoid the cuts of the two new radicands. -/
def rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1))))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))]
  description := "Even quartic square-root factorization away from the two new cuts" }

def rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = 1`, `c = -1`, `d = e = 1`, near `x = 1/2`. -/
theorem rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have rootD := complex_root_two_defined_iff E
  have K := L.pow
  have p4 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 4 = z ^ 4 := by simpa using K.pow_int z 4
  have hF := hF.self_of_nhds
  simp only [rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewritingAwayFromBranchCuts, rubi01_02_02_03Rule087OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [K.pow_neg_one, K.pow_two, p4, rootD] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc hF ⊢
  obtain ⟨a0, c0, _, hD⟩ := hc
  have hq := L.root_sq _ ((rootD _).2 hD)
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  obtain ⟨n1, n2, fac⟩ := quartic_unit_factors a0 c0 hq
  casesm* _ ∧ _
  have hR : I.root (a + b * t ^ 2 + c * t ^ 4) 2 ≠ 0 := by first | assumption | exact right_ne_zero_of_mul (by assumption)
  have hW : I.rootDefined (a + b * t ^ 2 + c * t ^ 4) 2 := (rootD _).2 (by assumption)
  have w0 : a + b * t ^ 2 + c * t ^ 4 ≠ 0 := fun z => hR ((pow_eq_zero_iff two_ne_zero).1 ((L.root_sq _ hW).trans z))
  refine ⟨⟨⟨.of_forall fun v => ?_, hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv n1 (mul_ne_zero two_ne_zero c0)⟩,
    .of_forall fun v => ?_, hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv n2 (mul_ne_zero two_ne_zero c0)⟩, fun ⟨s1, s2⟩ => ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial
  · repeat' apply And.intro
    all_goals first | assumption | trivial
  have hU : I.rootDefined (1 + 2 * c * t ^ 2 * (b + -1 * q)⁻¹) 2 := (rootD _).2 (.inl s1)
  have hV : I.rootDefined (1 + 2 * c * t ^ 2 * (b + q)⁻¹) 2 := (rootD _).2 (.inl s2)
  have r1 := (L.root_sq_eq_and_root_ne_zero ⟨hU, Complex.slitPlane_ne_zero s1⟩).2.2.2
  have r2 := (L.root_sq_eq_and_root_ne_zero ⟨hV, Complex.slitPlane_ne_zero s2⟩).2.2.2
  refine ⟨?_, ?_, L.hasDerivAt_root_product_div_root_eq_zero a0
    (hasDerivAt_quartic_unit_factor c _ t) (hasDerivAt_quartic_unit_factor c _ t)
    (hasDerivAt_even_quartic a b c t) hU hV hW w0 fac, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *; tauto)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *; tauto)
  · have hcancel (A B W : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) : A * B * W⁻¹ * (A * B)⁻¹ = W⁻¹ := by
      rw [mul_comm _ W⁻¹, mul_assoc, mul_inv_cancel₀ (mul_ne_zero hA hB), mul_one]
    have heq := congrArg (fun z : ℂ => (((d + e * t ^ 2))⁻¹) * z) (hcancel _ _ (I.root (a + b * t ^ 2 + c * t ^ 4) 2) r1 r2)
    simp only [mul_inv] at heq ⊢
    linear_combination heq

/-- Keep the printed formula and avoid the cuts of the two new radicands. -/
def rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewriting with
  id := "integration.rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.int (-1))))), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.int 2))) (.pow (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1)))))]
  description := "Even quartic square-root factorization away from the two new cuts" }

def rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = 1`, `c = -1`, `d = e = 1`, near `x = 1/2`. -/
theorem rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have rootD := complex_root_two_defined_iff E
  have K := L.pow
  have p4 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 4 = z ^ 4 := by simpa using K.pow_int z 4
  have hF := hF.self_of_nhds
  simp only [rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewritingAwayFromBranchCuts, rubi01_02_02_03Rule101SqrtQuadraticBinomialOverSqrtQuarticTrinomialRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [K.pow_neg_one, K.pow_two, p4, rootD] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc hF ⊢
  obtain ⟨a0, c0, _, hD⟩ := hc
  have hq := L.root_sq _ ((rootD _).2 hD)
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  obtain ⟨n1, n2, fac⟩ := quartic_unit_factors a0 c0 hq
  casesm* _ ∧ _
  have hR : I.root (a + b * t ^ 2 + c * t ^ 4) 2 ≠ 0 := by first | assumption | exact right_ne_zero_of_mul (by assumption)
  have hW : I.rootDefined (a + b * t ^ 2 + c * t ^ 4) 2 := (rootD _).2 (by assumption)
  have w0 : a + b * t ^ 2 + c * t ^ 4 ≠ 0 := fun z => hR ((pow_eq_zero_iff two_ne_zero).1 ((L.root_sq _ hW).trans z))
  refine ⟨⟨⟨.of_forall fun v => ?_, hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv n1 (mul_ne_zero two_ne_zero c0)⟩,
    .of_forall fun v => ?_, hasNonzeroDerivativeNear_one_add_mul_sq_mul_inv n2 (mul_ne_zero two_ne_zero c0)⟩, fun ⟨s1, s2⟩ => ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial
  · repeat' apply And.intro
    all_goals first | assumption | trivial
  have hU : I.rootDefined (1 + 2 * c * t ^ 2 * (b + -1 * q)⁻¹) 2 := (rootD _).2 (.inl s1)
  have hV : I.rootDefined (1 + 2 * c * t ^ 2 * (b + q)⁻¹) 2 := (rootD _).2 (.inl s2)
  have r1 := (L.root_sq_eq_and_root_ne_zero ⟨hU, Complex.slitPlane_ne_zero s1⟩).2.2.2
  have r2 := (L.root_sq_eq_and_root_ne_zero ⟨hV, Complex.slitPlane_ne_zero s2⟩).2.2.2
  refine ⟨?_, ?_, L.hasDerivAt_root_product_div_root_eq_zero a0
    (hasDerivAt_quartic_unit_factor c _ t) (hasDerivAt_quartic_unit_factor c _ t)
    (hasDerivAt_even_quartic a b c t) hU hV hW w0 fac, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *; tauto)
  · repeat' apply And.intro
    all_goals first | assumption | trivial | (simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *; tauto)
  · have hcancel (A B W : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) : A * B * W⁻¹ * (A * B)⁻¹ = W⁻¹ := by
      rw [mul_comm _ W⁻¹, mul_assoc, mul_inv_cancel₀ (mul_ne_zero hA hB), mul_one]
    have heq := congrArg (fun z : ℂ => ((I.root (d + e * t ^ 2) 2)) * z) (hcancel _ _ (I.root (a + b * t ^ 2 + c * t ^ 4) 2) r1 r2)
    simp only [mul_inv] at heq ⊢
    linear_combination heq

end

end OSR.Rubi
