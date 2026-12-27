module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules080To090OfXPower
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.4 #77: rewriting as the same integral. -/
theorem rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated.conditions
      rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated.body rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated.result
      rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated_holds_real : rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated_holds_complex : rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_04Rule085XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.3.4 #78: rewriting as the same integral. -/
theorem rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated.conditions
      rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated.body rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated.result
      rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated_holds_real : rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated.HoldsForAllExponents .real :=
  rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated_holds_complex : rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_03_04Rule086XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 5.3.4 #79: splitting into two integrals. -/
theorem rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.conditions
      rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.body rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.result
      rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule087XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, hi1, ho2, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = P.pow (d + c ^ 2 * d * t ^ 2) q /
    (d + c ^ 2 * d * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z1 = z4 at *
  field_simp
  subst hz4
  grind

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction.conditions rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction.body rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction.result rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H10) (by linear_combination h)
  have hn2 : d + c ^ 2 * d * x ^ 2 ≠ 0 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring]
    exact mul_ne_zero (H4) (hn1)
  have hn5 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn6 : f * (m + 2) ≠ 0 := by
    rw [show f * (m + 2) = f * (m + 2) by ring]
    exact mul_ne_zero (H2) (hn5)
  have hn7 : m + 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne_zero H9 hn2)⟩, ⟨H8, H10⟩, H9, (L.root_ne_zero H9 hn2)⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H9⟩,
      H10⟩, hn6⟩, hn6⟩, hn7⟩, fun _ => hn2, fun _ => FunctionHasDerivativeAt.arctan ac H10 rfl⟩, ?_⟩
  have hx1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H9 hn2)
  have hx2 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H10)
  have hs1 := L.root_sq _ H9
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X2 at *
  generalize I.arctan (c * x) = X3 at *
  have hd_hs1 : (c ^ 2 * x ^ 2 + 1) ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : d = X2 ^ 2 / (c ^ 2
      * x ^ 2 + 1) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 ^ 2 / (c ^ 2 * x ^ 2 + 1) + c ^ 2 * (X2 ^ 2 / (c ^ 2 * x ^ 2 + 1))
      * x ^ 2 = D1 at *
  generalize eD2 : 1 + (c * x) ^ 2 = D2 at *
  generalize eD3 : m + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction.heads rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction.heads], fun E _ =>
    rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction.heads rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy.conditions rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy.body
        rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy.result rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H10) (by linear_combination h)
  have hn2 : d + c ^ 2 * d * x ^ 2 ≠ 0 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring]
    exact mul_ne_zero (H4) (hn1)
  have hn5 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn6 : f * (m + 2) ≠ 0 := by
    rw [show f * (m + 2) = f * (m + 2) by ring]
    exact mul_ne_zero (H2) (hn5)
  have hn7 : m + 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne_zero H9 hn2)⟩, ⟨H8, H10⟩, H9, (L.root_ne_zero H9 hn2)⟩, ⟨⟨⟨⟨⟨⟨hp1.1, H9⟩,
      H10⟩, hn6⟩, hn6⟩, hn7⟩, fun _ => hn2, fun _ => FunctionHasDerivativeAt.arctan ac H10 rfl⟩, ?_⟩
  have hx1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H9 hn2)
  have hx2 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H10)
  have hs1 := L.root_sq _ H9
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X2 at *
  generalize I.arctan (c * x) = X3 at *
  have hd_hs1 : (c ^ 2 * x ^ 2 + 1) ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : d = X2 ^ 2 / (c ^ 2
      * x ^ 2 + 1) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 ^ 2 / (c ^ 2 * x ^ 2 + 1) + c ^ 2 * (X2 ^ 2 / (c ^ 2 * x ^ 2 + 1))
      * x ^ 2 = D1 at *
  generalize eD2 : 1 + (c * x) ^ 2 = D2 at *
  generalize eD3 : m + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy.heads rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy.heads], fun E _ =>
    rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy.heads rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule083XPowerTimesSqrtQuadraticBinomialTimesLinearInArctanReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction.conditions rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction.body rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction.result rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn2 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination f * h)
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (ac.ne _ H11) (by
    rw [show 1 + (c * x)⁻¹ ^ 2 = (c ^ 2 * x ^ 2 + 1) * (1 / (c ^ 2 * x ^ 2)) by (field_simp), h,
        zero_mul])
  have hn3 : d + c ^ 2 * d * x ^ 2 ≠ 0 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring]
    exact mul_ne_zero (H4) (hn1)
  have hn6 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn7 : f * (m + 2) ≠ 0 := by
    rw [show f * (m + 2) = f * (m + 2) by ring]
    exact mul_ne_zero (H2) (hn6)
  have hn8 : m + 2 ≠ 0 := fun h => hn6 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H9, (L.root_ne_zero H9 hn3)⟩, ⟨H8, H10, H11⟩, H9, (L.root_ne_zero H9 hn3)⟩, ⟨⟨⟨⟨⟨⟨hp1.1,
      H9⟩, H10, H11⟩, hn7⟩, hn7⟩, hn8⟩, fun _ => hn3, fun _ => FunctionHasDerivativeAt.arctan ac H11 rfl⟩, ?_⟩
  have hx1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H9 hn3)
  have hx2 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := (ac.ne _ H11)
  have hs1 := L.root_sq _ H9
  generalize P.pow (f * x) m = X1 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X2 at *
  generalize I.arctan (c * x)⁻¹ = X3 at *
  have hd_hs1 : (c ^ 2 * x ^ 2 + 1) ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : d = X2 ^ 2 / (c ^ 2
      * x ^ 2 + 1) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X2 ^ 2 / (c ^ 2 * x ^ 2 + 1) + c ^ 2 * (X2 ^ 2 / (c ^ 2 * x ^ 2 + 1))
      * x ^ 2 = D1 at *
  generalize eD2 : 1 + (c * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : m + 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction.heads rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction.heads], fun E _ =>
    rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction.heads rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi05_03_04Rule084XPowerTimesSqrtQuadraticBinomialTimesLinearInArccotReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
