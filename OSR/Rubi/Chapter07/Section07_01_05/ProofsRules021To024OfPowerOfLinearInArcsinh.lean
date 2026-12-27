module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.5 #17: rewriting as another integral. -/
theorem rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.conditions
      rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.body rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.result
      rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have hi1 := hcs
  have hbcn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_holds_real : rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .real :=
  rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_holds_complex : rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_05Rule024TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (E : QuadraticRadicandNonzeroLaw I)
    (S : PositiveScaleLaws I P) (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.conditions rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.body rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.result rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨rfl, Hg1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a + I.fn .arcsinh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arcsinh (c * x) * b) ^ (k1 + 1) = (a + I.fn .arcsinh (c * x) * b) ^ k1
      * (a + I.fn .arcsinh (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1
      * (a + I.fn .arcsinh (c * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsinh (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k1 : 𝕜) + 1) = b * c * I.root d 2 * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FunctionHasDerivativeAt.ln lc H8 rfl,
      fun _ => FunctionHasDerivativeAt.arcsinh ic H9 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq1 : I.root (d + c ^ 2 * d * x ^ 2) 2 = I.root d 2 * I.root (1 + (c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1)) (by ring)
  refine eq_of_eq_add_mul_sub (((a + I.fn .arcsinh (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + c ^ 2 * d * x ^ 2) 2 * I.root (1 + (c * x) ^ 2) 2
      * I.root d 2)) hq1 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn4 : 0 ^ 2 - 4 * d * (c ^ 2 * d) ≠ 0 := by
    rw [show 0 ^ 2 - 4 * d * (c ^ 2 * d) = (-4) * c ^ 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (pow_ne_zero _
        (L.root_of_pos _ Hg1).2)
  have hn5 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => E.quadratic d 0 (c ^ 2 * d) x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1) hn4
          (by linear_combination d * h)
  have hn6 : 1 + (c * x) ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hx2 : I.root (1 + (c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1) hn6)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsinh (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + (c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads], fun E _ =>
    rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (QuadraticRadicandNonzeroLaw.realWithHeads E)
      (PositiveScaleLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E)
        (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (E : QuadraticRadicandNonzeroLaw I)
    (S : PositiveScaleLaws I P) (lc : LogDerivativeLaws I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.conditions rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.body
        rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.result rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨rfl, Hg1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, H11, H12⟩ := hF
  have hn1 : a + I.fn .arcsinh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arcsinh (c * x) * b) ^ (k1 + 1) = (a + I.fn .arcsinh (c * x) * b) ^ k1
      * (a + I.fn .arcsinh (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arcsinh (c * x) * b) ^ k1
      * (a + I.fn .arcsinh (c * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsinh (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * c * I.root d 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k1 : 𝕜) + 1) = b * c * I.root d 2 * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (L.root_of_pos _ Hg1).1
        ((L.root_of_pos _ Hg1).2)))) (hn2)
  refine ⟨⟨⟨H9, hp2.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨H7, H8⟩, H9, hp2.1⟩, (L.root_of_pos _ Hg1).1,
      hn3⟩, (L.root_of_pos _ Hg1).1, hn3⟩, ⟨⟨fun _ => FunctionHasDerivativeAt.ln lc H8 rfl,
      fun _ => FunctionHasDerivativeAt.arcsinh ic H9 rfl⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hq1 : I.root (d + c ^ 2 * d * x ^ 2) 2 = I.root d 2 * I.root (1 + (c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg1 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1)) (by ring)
  refine eq_of_eq_add_mul_sub (((a + I.fn .arcsinh (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m)) / (I.root (d + c ^ 2 * d * x ^ 2) 2 * I.root (1 + (c * x) ^ 2) 2
      * I.root d 2)) hq1 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H7)
  have hn4 : 0 ^ 2 - 4 * d * (c ^ 2 * d) ≠ 0 := by
    rw [show 0 ^ 2 - 4 * d * (c ^ 2 * d) = (-4) * c ^ 2 * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ H5)) (pow_ne_zero _
        (L.root_of_pos _ Hg1).2)
  have hn5 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => E.quadratic d 0 (c ^ 2 * d) x
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1) hn4
          (by linear_combination d * h)
  have hn6 : 1 + (c * x) ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hx2 : I.root (1 + (c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1) hn6)
  have hx3 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg1).1 ((L.root_of_pos _ Hg1).2))
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn7 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize I.fn .arcsinh (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X4 at *
  generalize I.ln (h₀ * X2) = X5 at *
  generalize I.root (1 + (c * x) ^ 2) 2 = X6 at *
  generalize I.root d 2 = X7 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads], fun E _ =>
    rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (QuadraticRadicandNonzeroLaw.realWithHeads E)
      (PositiveScaleLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (inverseFunctionDerivativeLaws_realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_01_05Rule021LogOfLinearPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E)
        (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)

end

end OSR.Rubi
