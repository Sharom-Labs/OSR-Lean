module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.OffLogLaws

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.5 #19: rewriting as another integral. -/
theorem rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions
      rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.result
      rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have hi1 := hcs
  have hbcn := chc.eventually_sqrt_factors_defined_ne_zero ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr6.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 hbcr6 hbcs6 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W1 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real : rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .real :=
  rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex : rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (lc : LogDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.conditions rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.body rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.result rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d1" = d1, env "e1" = e1, env "d2" = d2, env "e2" = e2 at *
  obtain ⟨hq1, hq2, Hg1, Ho1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hn1 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arccosh (c * x) * b) ^ (k1 + 1) = (a + I.fn .arccosh (c * x) * b) ^ k1
      * (a + I.fn .arccosh (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arccosh (c * x) * b) ^ k1
      * (a + I.fn .arccosh (c * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arccosh (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H11))
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : d2 ≠ 0 := fun h => H7 (by linear_combination -c * h)
  have hn3 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)) (hn2)
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn5 : b * c * I.root (-1 * d1 * d2) 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * ((k1 : 𝕜) + 1) = b * c * I.root (-1 * d1 * d2) 2
        * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho1).2).1) hn3)))
        (hn4)
  have hn6 : -1 + c * x ≠ 0 := neg_one_add_ne_zero_of_arccosh_linear hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.2.1) H5 (by ring)
  refine ⟨⟨⟨H10, hp2.1⟩, (L.pow.ne_zero _ _ H8)⟩, ⟨⟨⟨⟨⟨H8, H9⟩, H10, hp2.1⟩,
      (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg1 Ho1).2).1), hn5⟩, (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho1).2).1), hn5⟩,
          ⟨⟨fun _ => FunctionHasDerivativeAt.ln lc H9 rfl, fun _ => FunctionHasDerivativeAt.arccosh hc H10 hn6 rfl⟩,
          fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_eq_mul_roots_of_linear_radicands S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg1 Ho1 (hc.root _ H10).2.1 (hc.root _ H10).1 ((L.root_ne_zero (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1) ((hc.root _ H10).2.2)))
              ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).1) hn6))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arccosh (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m))) / (I.root (d2 + (-(c * d2)) * x) 2 * I.root (-1 * d1 * d2) 2 * I.root (d1 + (c
      * d1) * x) 2)) hq3 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H8)
  have hn9 : c * x - 1 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn10 : d2 + (-(c * d2)) * x ≠ 0 := by
    rw [show d2 + (-(c * d2)) * x = (-1) * d2 * (c * x - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn9)
  have hx2 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne_zero H13 hn10)
  have hx3 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg1 Ho1).2).1) hn3)
  have hn11 : c * x + 1 ≠ 0 := fun h => (hc.root _ H10).2.2 (by linear_combination h)
  have hn12 : d1 + (c * d1) * x ≠ 0 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring]
    exact mul_ne_zero ((L.root_of_pos _ Hg1).2) (hn11)
  have hx4 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne_zero H12 hn12)
  have hx5 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1)
          ((hc.root _ H10).2.2))
  have hx6 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H10).1) hn6)
  have hx7 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn13 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d1 + (c * d1) * x) 2 = X4 at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = X5 at *
  generalize I.ln (h₀ * X2) = X6 at *
  generalize I.root (-1 + c * x) 2 = X7 at *
  generalize I.root (1 + c * x) 2 = X8 at *
  generalize I.root (-1 * d1 * d2) 2 = X9 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads], fun E _ =>
    rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (PositiveScaleLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        (ArccoshDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
