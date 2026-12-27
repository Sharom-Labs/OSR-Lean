module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules001To002WithArccotOrArctanOfBinomialByReduction
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules005To012OfArctanOrArccotOfBinomial
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules049To051OfLinearPowerByReduction
import OSR.Toolkit.ArctanByParts
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionRule

@[expose] public section

set_option linter.unusedSimpArgs false

/-!
# Rubi section 5.3.7: integration by parts with `arctan w` and `arctan (1/w)`, over ℝ and, off the branch cuts, over ℂ

Here `w` is `a + b x^n`, `c x/√(a + b x²)`, `tanh (a + b x)`, or `coth (a + b x)`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `a + b x^n` varies, or it is a constant `c` with `g c > 0`, for `g c = 1 + c²` or `g c = 1 + 1/c²`. -/
theorem Section05_03_07.monomial_varies_or_always_off_cut {E : HeadInterpretation ℂ} (g : ℂ → ℂ) {a b n : ℂ}
    (hb : b ≠ 0 ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (g a)) (hn : n ≠ 0 ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (g (a + b))) :
    (b ≠ 0 ∧ n ≠ 0) ∨ ∀ t, g (a + b * (PowerExtension.complexWithHeads E).pow t n) ∈ Complex.slitPlane := by
  by_cases b0 : b = 0
  · exact .inr fun t => by simpa [b0] using mem_slitPlane_of_pos (hb.resolve_left (not_not.2 b0))
  by_cases n0 : n = 0
  · refine .inr fun t => ?_
    have := (InterpretationLaws.complexWithHeads E).pow.pow_int t 0
    simp only [Int.cast_zero, zpow_zero] at this
    simpa [n0, this] using mem_slitPlane_of_pos (hn.resolve_left (not_not.2 n0))
  · exact .inl ⟨b0, n0⟩

theorem rubi05_03_07Rule001ArctanOfBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule001ArctanOfBinomialReduction.heads rubi05_03_07Rule001ArctanOfBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule001ArctanOfBinomialReduction.heads], fun E _ =>
    rubi05_03_07Rule001ArctanOfBinomialReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (PowerAlgebraLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule001ArctanOfBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule001ArctanOfBinomialReduction.heads rubi05_03_07Rule001ArctanOfBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule001ArctanOfBinomialReduction.heads]) (fun E _ => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => by
      simp only [rubi05_03_07Rule001ArctanOfBinomialReduction] at hc ⊢
      read_rule at hc ⊢
      obtain ⟨h1, h2⟩ | h := Section05_03_07.monomial_varies_or_always_off_cut (E := E) (fun u => 1 + u ^ 2) hc.1 hc.2
      · exact .inl ⟨[.ne (.var "b") (.int 0), .ne (.var "n") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, h1, h2], branchCutsAreThin_of_moves (by decide)⟩
      · exact .inr fun t ht => ⟨ht.1, h t⟩)
    fun E _ => rubi05_03_07Rule001ArctanOfBinomialReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (PowerAlgebraLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule002ArccotOfBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule002ArccotOfBinomialReduction.heads rubi05_03_07Rule002ArccotOfBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule002ArccotOfBinomialReduction.heads], fun E _ =>
    rubi05_03_07Rule002ArccotOfBinomialReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (PowerAlgebraLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule002ArccotOfBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule002ArccotOfBinomialReduction.heads rubi05_03_07Rule002ArccotOfBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule002ArccotOfBinomialReduction.heads]) (fun E _ => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => by
      simp only [rubi05_03_07Rule002ArccotOfBinomialReduction] at hc ⊢
      read_rule at hc ⊢
      obtain ⟨h1, h2⟩ | h := Section05_03_07.monomial_varies_or_always_off_cut (E := E) (fun u => 1 + (u ^ 2)⁻¹) (hc.1.imp_right And.right) (hc.2.imp_right And.right)
      · exact .inl ⟨[.ne (.var "b") (.int 0), .ne (.var "n") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, h1, h2], branchCutsAreThin_of_moves (by decide)⟩
      · exact .inr fun t ht => ⟨ht.1, by simpa using h t⟩)
    fun E _ => rubi05_03_07Rule002ArccotOfBinomialReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (PowerAlgebraLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction.heads rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction.heads], fun E _ =>
    rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (PowerAlgebraLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction.heads rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction.heads]) (fun E _ => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => by
      simp only [rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction] at hc ⊢
      read_rule at hc ⊢
      obtain ⟨-, hc⟩ := hc
      obtain ⟨h1, h2⟩ | h := Section05_03_07.monomial_varies_or_always_off_cut (E := E) (fun u => 1 + u ^ 2) hc.1 hc.2
      · exact .inl ⟨[.ne (.var "b") (.int 0), .ne (.var "n") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, h1, h2], branchCutsAreThin_of_moves (by decide)⟩
      · exact .inr fun t ht => ⟨ht.2.1, h t⟩)
    fun E _ => rubi05_03_07Rule005XPowerTimesArctanOfBinomialReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (PowerAlgebraLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction.heads rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction.heads], fun E _ =>
    rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (PowerAlgebraLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction.heads rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction.heads]) (fun E _ => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => by
      simp only [rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction] at hc ⊢
      read_rule at hc ⊢
      obtain ⟨-, hc⟩ := hc
      obtain ⟨h1, h2⟩ | h := Section05_03_07.monomial_varies_or_always_off_cut (E := E) (fun u => 1 + (u ^ 2)⁻¹) (hc.1.imp_right And.right) (hc.2.imp_right And.right)
      · exact .inl ⟨[.ne (.var "b") (.int 0), .ne (.var "n") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, h1, h2], branchCutsAreThin_of_moves (by decide)⟩
      · exact .inr fun t ht => ⟨ht.2.1, by simpa using h t⟩)
    fun E _ => rubi05_03_07Rule006XPowerTimesArccotOfBinomialReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E) (PowerAlgebraLaws.complex_away_from_log_cut E)

/-- `arctan w` and `arctan (1/w)` where they are defined, from the derivative of `w`. -/
theorem Section05_03_07.hasDerivAt_arctan_and_arctan_inv_comp (A : ArctanDerivativeLaws I) {w : 𝕜 → 𝕜} {w' t : 𝕜} (hw : HasDerivAt w w' t) :
    (I.arctanDefined (w t) → 1 + w t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => I.arctan (w v)) (w' * (1 + w t ^ 2)⁻¹) t) ∧
      (w t ≠ 0 → I.arctanDefined (w t)⁻¹ →
        1 + w t ^ 2 ≠ 0 ∧ HasDerivAt (fun v => I.arctan (w v)⁻¹) (-(w' * (1 + w t ^ 2)⁻¹)) t) := by
  refine ⟨fun h => ⟨A.ne _ h, (hasDerivAt_fun_comp (A.arctan _ h) hw).congr_deriv (by ring)⟩, fun h0 h => ?_⟩
  have h1 : 1 + w t ^ 2 ≠ 0 := fun e => A.ne _ h (by field_simp; linear_combination e)
  refine ⟨h1, (hasDerivAt_fun_comp (f := fun v => (w v)⁻¹) (A.arctan _ h) (hw.fun_inv h0)).congr_deriv ?_⟩
  have h3 : 1 + (w t)⁻¹ ^ 2 = (1 + w t ^ 2) * ((w t) ^ 2)⁻¹ := by field_simp; ring
  rw [h3, mul_inv, inv_inv]
  field_simp

/-- The derivative of `w = c x/√(a + b x²)`, divided by `1 + w²`, for `b = -c²`. -/
theorem Section05_03_07.hasDerivAt_linear_div_sqrt_quadratic_in_section_05_03_07 (ic : InverseFunctionDerivativeLaws I) {a b c t : 𝕜} (hb : b + c ^ 2 = 0) (h : I.rootDefined (a + b * t ^ 2) 2)
    (h0 : I.root (a + b * t ^ 2) 2 ≠ 0) :
    ∃ w', HasDerivAt (fun v => c * v * (I.root (a + b * v ^ 2) 2)⁻¹) w' t ∧
      (1 + (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) ^ 2 ≠ 0 →
        w' * (1 + (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) ^ 2)⁻¹ = c * (I.root (a + b * t ^ 2) 2)⁻¹) := by
  have h1 := ic.root_sq _ h
  have h2 := ic.radicand_ne_zero_of_root_ne_zero h h0
  have hr := hasDerivAt_fun_comp (f := fun v => a + b * v ^ 2) (ic.root _ h h2)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a)
  refine ⟨_, ((hasDerivAt_id' t).const_mul c).fun_mul (hr.fun_inv h0), fun h3 => ?_⟩
  obtain rfl : b = -c ^ 2 := by linear_combination hb
  generalize I.root (a + -c ^ 2 * t ^ 2) 2 = r at *
  have h4 : r ^ 2 + (c * t) ^ 2 ≠ 0 := fun e => h3 (by field_simp; linear_combination e)
  have h5 : 1 + (c * t * r⁻¹) ^ 2 = (r ^ 2 + (c * t) ^ 2) * (r ^ 2)⁻¹ := by field_simp
  have h6 : c ^ 2 * t ^ 2 + r ^ 2 ≠ 0 := fun e => h4 (by linear_combination e)
  have h7 : r ^ 2 + c ^ 2 * t ^ 2 ≠ 0 := fun e => h4 (by linear_combination e)
  rw [h5]
  field_simp
  ring

theorem rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.x rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.body rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.result rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hr, r0⟩, hA⟩ := ht
  obtain ⟨w', hw, e⟩ := Section05_03_07.hasDerivAt_linear_div_sqrt_quadratic_in_section_05_03_07 ic hc hr r0
  obtain ⟨h1, h2⟩ := (Section05_03_07.hasDerivAt_arctan_and_arctan_inv_comp A hw).1 hA
  rw [e h1] at h2
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, (hasDerivAt_id' t).fun_mul h2, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hr, r0, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hr, r0, hA, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · ring

theorem rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.heads rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.heads], fun E _ => rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.heads rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_sqrt (cs := rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions) (a := "a") (b := "b") (c := "c")
      (by decide) (by decide) (by decide) (fun env h => by
        have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction])
        simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] using H) (by decide))
    fun E _ => rubi05_03_07Rule013ArctanOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.x rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.body rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.result rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hr, r0⟩, w0⟩, hA⟩ := ht
  obtain ⟨w', hw, e⟩ := Section05_03_07.hasDerivAt_linear_div_sqrt_quadratic_in_section_05_03_07 ic hc hr r0
  obtain ⟨h1, h2⟩ := (Section05_03_07.hasDerivAt_arctan_and_arctan_inv_comp A hw).2 w0 hA
  rw [e h1] at h2
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, (hasDerivAt_id' t).fun_mul h2, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hr, r0, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hr, r0, hA, w0, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · ring

theorem rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.heads rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.heads], fun E _ => rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.heads rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_sqrt_inv (cs := rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction.conditions) (a := "a") (b := "b") (c := "c")
      (by decide) (by decide) (by decide) (fun env h => by
        have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction])
        simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] using H) (by decide))
    fun E _ => rubi05_03_07Rule014ArccotOfQuotientOfXBySqrtQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem Section05_03_07.inv_cosh_sq_div_one_add_tanh_sq (F : TrigAndExpLaws I) {a b t : 𝕜} (h0 : I.fn .cosh (a + b * t) ≠ 0) (h1 : 1 + I.fn .tanh (a + b * t) ^ 2 ≠ 0) :
    I.fn .cosh (2 * a + 2 * b * t) ≠ 0 ∧ (I.fn .cosh (a + b * t) ^ 2)⁻¹ * b * (1 + I.fn .tanh (a + b * t) ^ 2)⁻¹ =
      b * I.fn .sech (2 * a + 2 * b * t) := by
  rw [F.sech_eq, show 2 * a + 2 * b * t = 2 * (a + b * t) by ring, cosh_two_mul F]
  rw [F.tanh_eq] at h1 ⊢
  generalize I.fn .cosh (a + b * t) = C at *
  generalize I.fn .sinh (a + b * t) = S at *
  have h4 : C ^ 2 + S ^ 2 ≠ 0 := fun h => h1 (by field_simp; linear_combination h)
  refine ⟨h4, ?_⟩
  rw [show 1 + (S * C⁻¹) ^ 2 = (C ^ 2 + S ^ 2) * (C ^ 2)⁻¹ by field_simp]
  field_simp

theorem Section05_03_07.inv_sinh_sq_div_one_add_coth_sq (F : TrigAndExpLaws I) {a b t : 𝕜} (h0 : I.fn .sinh (a + b * t) ≠ 0) (h1 : 1 + I.fn .coth (a + b * t) ^ 2 ≠ 0) :
    I.fn .cosh (2 * a + 2 * b * t) ≠ 0 ∧ -(I.fn .sinh (a + b * t) ^ 2)⁻¹ * b * (1 + I.fn .coth (a + b * t) ^ 2)⁻¹ =
      -(b * I.fn .sech (2 * a + 2 * b * t)) := by
  rw [F.sech_eq, show 2 * a + 2 * b * t = 2 * (a + b * t) by ring, cosh_two_mul F]
  rw [F.coth_eq] at h1 ⊢
  generalize I.fn .cosh (a + b * t) = C at *
  generalize I.fn .sinh (a + b * t) = S at *
  have h4 : C ^ 2 + S ^ 2 ≠ 0 := fun h => h1 (by field_simp; linear_combination h)
  refine ⟨h4, ?_⟩
  rw [show 1 + (C * S⁻¹) ^ 2 = (C ^ 2 + S ^ 2) * (S ^ 2)⁻¹ by field_simp; ring]
  field_simp

theorem rubi05_03_07Rule045ArctanOfTanhReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi05_03_07Rule045ArctanOfTanhReduction.x rubi05_03_07Rule045ArctanOfTanhReduction.conditions rubi05_03_07Rule045ArctanOfTanhReduction.body rubi05_03_07Rule045ArctanOfTanhReduction.result rubi05_03_07Rule045ArctanOfTanhReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule045ArctanOfTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hA⟩ := ht
  clear hc
  have h0 := F.tanh_ne _ hT
  have hw := hasDerivAt_fun_comp (f := fun v => env "a" + env "b" * v) (Section05_03_07.hasDerivAt_tanh F h0) (hasStrictDerivAt_affine (env "a") (env "b") t).hasDerivAt
  obtain ⟨h1, h2⟩ := (Section05_03_07.hasDerivAt_arctan_and_arctan_inv_comp A hw).1 hA
  obtain ⟨h3, e⟩ := Section05_03_07.inv_cosh_sq_div_one_add_tanh_sq F h0 h1
  have h4 := F.sech_of _ h3
  rw [e] at h2
  have hAU := (hasDerivAt_id' t).fun_mul h2
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [h4, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hT, hA, mul_eq_zero, or_self, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · ring

theorem rubi05_03_07Rule045ArctanOfTanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule045ArctanOfTanhReduction.heads rubi05_03_07Rule045ArctanOfTanhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule045ArctanOfTanhReduction.heads], fun E _ => rubi05_03_07Rule045ArctanOfTanhReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule045ArctanOfTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule045ArctanOfTanhReduction.heads rubi05_03_07Rule045ArctanOfTanhReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule045ArctanOfTanhReduction.heads]) (fun E _ => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => by
      by_cases b0 : env "b" = 0
      · refine .inr fun t ht => ?_
        simp only [rubi05_03_07Rule045ArctanOfTanhReduction] at hc ht ⊢
        read_rule at hc ht ⊢
        have h := mem_slitPlane_of_pos (hc.resolve_left (not_not.2 b0)).2
        exact ⟨ht.1, by simpa [b0] using h⟩
      refine .inl ⟨[.ne (.var "b") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, b0], branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_⟩
      simp only [rubi05_03_07Rule045ArctanOfTanhReduction] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨hT, hA⟩ := ht
      have b0 := hc
      have R := ExponentialRatioInArctanByParts.tanh hT
      have hw := R.hasDerivAt 0 1
      simp only [zero_add, one_mul] at hw
      have h0 := R.slope_ne one_ne_zero (mul_ne_zero two_ne_zero b0)
      exact ⟨_, hT, hw, h0⟩)
    fun E _ => rubi05_03_07Rule045ArctanOfTanhReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (TrigAndExpLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule046ArccotOfTanhReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi05_03_07Rule046ArccotOfTanhReduction.x rubi05_03_07Rule046ArccotOfTanhReduction.conditions rubi05_03_07Rule046ArccotOfTanhReduction.body rubi05_03_07Rule046ArccotOfTanhReduction.result rubi05_03_07Rule046ArccotOfTanhReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule046ArccotOfTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hA⟩ := ht
  clear hc
  have h0 := F.tanh_ne _ hT
  have hw := hasDerivAt_fun_comp (f := fun v => env "a" + env "b" * v) (Section05_03_07.hasDerivAt_tanh F h0) (hasStrictDerivAt_affine (env "a") (env "b") t).hasDerivAt
  obtain ⟨h1, h2⟩ := (Section05_03_07.hasDerivAt_arctan_and_arctan_inv_comp A hw).2 w0 hA
  obtain ⟨h3, e⟩ := Section05_03_07.inv_cosh_sq_div_one_add_tanh_sq F h0 h1
  have h4 := F.sech_of _ h3
  rw [e] at h2
  have hAU := (hasDerivAt_id' t).fun_mul h2
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [h4, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hT, hA, w0, mul_eq_zero, or_self, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · ring

theorem rubi05_03_07Rule046ArccotOfTanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule046ArccotOfTanhReduction.heads rubi05_03_07Rule046ArccotOfTanhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule046ArccotOfTanhReduction.heads], fun E _ => rubi05_03_07Rule046ArccotOfTanhReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule046ArccotOfTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule046ArccotOfTanhReduction.heads rubi05_03_07Rule046ArccotOfTanhReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule046ArccotOfTanhReduction.heads]) (fun E _ => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => by
      by_cases b0 : env "b" = 0
      · refine .inr fun t ht => ?_
        simp only [rubi05_03_07Rule046ArccotOfTanhReduction] at hc ht ⊢
        read_rule at hc ht ⊢
        have h := mem_slitPlane_of_pos (hc.resolve_left (not_not.2 b0)).2
        have F := TrigAndExpLaws.complexWithHeads E
        exact ⟨ht.1, by simpa [b0, F.tanh_eq, F.coth_eq, mul_comm] using h⟩
      refine .inl ⟨[.ne (.var "b") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, b0], branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_⟩
      simp only [rubi05_03_07Rule046ArccotOfTanhReduction] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨⟨hT, w0⟩, hA⟩ := ht
      have b0 := hc
      have R := ExponentialRatioInArctanByParts.tanh hT
      have hw := R.hasDerivAt 0 1
      simp only [zero_add, one_mul] at hw
      have h0 := R.slope_ne one_ne_zero (mul_ne_zero two_ne_zero b0)
      exact ⟨_, ⟨hT, w0⟩, hw.fun_inv w0, div_ne_zero (neg_ne_zero.2 h0) (pow_ne_zero 2 w0)⟩)
    fun E _ => rubi05_03_07Rule046ArccotOfTanhReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (TrigAndExpLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule047ArctanOfCothReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi05_03_07Rule047ArctanOfCothReduction.x rubi05_03_07Rule047ArctanOfCothReduction.conditions rubi05_03_07Rule047ArctanOfCothReduction.body rubi05_03_07Rule047ArctanOfCothReduction.result rubi05_03_07Rule047ArctanOfCothReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule047ArctanOfCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hT, hA⟩ := ht
  clear hc
  have h0 := F.coth_ne _ hT
  have hw := hasDerivAt_fun_comp (f := fun v => env "a" + env "b" * v) (Section05_03_07.hasDerivAt_coth F h0) (hasStrictDerivAt_affine (env "a") (env "b") t).hasDerivAt
  obtain ⟨h1, h2⟩ := (Section05_03_07.hasDerivAt_arctan_and_arctan_inv_comp A hw).1 hA
  obtain ⟨h3, e⟩ := Section05_03_07.inv_sinh_sq_div_one_add_coth_sq F h0 h1
  have h4 := F.sech_of _ h3
  rw [e] at h2
  have hAU := (hasDerivAt_id' t).fun_mul h2
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [h4, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hT, hA, mul_eq_zero, or_self, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · ring

theorem rubi05_03_07Rule047ArctanOfCothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule047ArctanOfCothReduction.heads rubi05_03_07Rule047ArctanOfCothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule047ArctanOfCothReduction.heads], fun E _ => rubi05_03_07Rule047ArctanOfCothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule047ArctanOfCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule047ArctanOfCothReduction.heads rubi05_03_07Rule047ArctanOfCothReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule047ArctanOfCothReduction.heads]) (fun E _ => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => by
      by_cases b0 : env "b" = 0
      · refine .inr fun t ht => ?_
        simp only [rubi05_03_07Rule047ArctanOfCothReduction] at hc ht ⊢
        read_rule at hc ht ⊢
        have h := mem_slitPlane_of_pos (hc.resolve_left (not_not.2 b0)).2
        exact ⟨ht.1, by simpa [b0] using h⟩
      refine .inl ⟨[.ne (.var "b") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, b0], branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_⟩
      simp only [rubi05_03_07Rule047ArctanOfCothReduction] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨hT, hA⟩ := ht
      have b0 := hc
      have R := ExponentialRatioInArctanByParts.coth hT
      have hw := R.hasDerivAt 0 1
      simp only [zero_add, one_mul] at hw
      have h0 := R.slope_ne one_ne_zero (mul_ne_zero two_ne_zero b0)
      exact ⟨_, hT, hw, h0⟩)
    fun E _ => rubi05_03_07Rule047ArctanOfCothReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (TrigAndExpLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule048ArccotOfCothReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi05_03_07Rule048ArccotOfCothReduction.x rubi05_03_07Rule048ArccotOfCothReduction.conditions rubi05_03_07Rule048ArccotOfCothReduction.body rubi05_03_07Rule048ArccotOfCothReduction.result rubi05_03_07Rule048ArccotOfCothReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule048ArccotOfCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hT, w0⟩, hA⟩ := ht
  clear hc
  have h0 := F.coth_ne _ hT
  have hw := hasDerivAt_fun_comp (f := fun v => env "a" + env "b" * v) (Section05_03_07.hasDerivAt_coth F h0) (hasStrictDerivAt_affine (env "a") (env "b") t).hasDerivAt
  obtain ⟨h1, h2⟩ := (Section05_03_07.hasDerivAt_arctan_and_arctan_inv_comp A hw).2 w0 hA
  obtain ⟨h3, e⟩ := Section05_03_07.inv_sinh_sq_div_one_add_coth_sq F h0 h1
  have h4 := F.sech_of _ h3
  rw [e] at h2
  have hAU := (hasDerivAt_id' t).fun_mul h2
  refine ⟨_, fun _ => -1 * env "b", _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [h4, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hT, hA, w0, mul_eq_zero, or_self, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · ring

theorem rubi05_03_07Rule048ArccotOfCothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule048ArccotOfCothReduction.heads rubi05_03_07Rule048ArccotOfCothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule048ArccotOfCothReduction.heads], fun E _ => rubi05_03_07Rule048ArccotOfCothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule048ArccotOfCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule048ArccotOfCothReduction.heads rubi05_03_07Rule048ArccotOfCothReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule048ArccotOfCothReduction.heads]) (fun E _ => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => by
      by_cases b0 : env "b" = 0
      · refine .inr fun t ht => ?_
        simp only [rubi05_03_07Rule048ArccotOfCothReduction] at hc ht ⊢
        read_rule at hc ht ⊢
        have h := mem_slitPlane_of_pos (hc.resolve_left (not_not.2 b0)).2
        have F := TrigAndExpLaws.complexWithHeads E
        exact ⟨ht.1, by simpa [b0, F.tanh_eq, F.coth_eq, mul_comm] using h⟩
      refine .inl ⟨[.ne (.var "b") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, b0], branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_⟩
      simp only [rubi05_03_07Rule048ArccotOfCothReduction] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨⟨hT, w0⟩, hA⟩ := ht
      have b0 := hc
      have R := ExponentialRatioInArctanByParts.coth hT
      have hw := R.hasDerivAt 0 1
      simp only [zero_add, one_mul] at hw
      have h0 := R.slope_ne one_ne_zero (mul_ne_zero two_ne_zero b0)
      exact ⟨_, ⟨hT, w0⟩, hw.fun_inv w0, div_ne_zero (neg_ne_zero.2 h0) (pow_ne_zero 2 w0)⟩)
    fun E _ => rubi05_03_07Rule048ArccotOfCothReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (TrigAndExpLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.x rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.conditions rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.body rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.result rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hA⟩ := ht
  obtain ⟨m1, f0, -⟩ := hc
  have h0 := F.tanh_ne _ hT
  have hw := hasDerivAt_fun_comp (f := fun v => env "a" + env "b" * v) (Section05_03_07.hasDerivAt_tanh F h0) (hasStrictDerivAt_affine (env "a") (env "b") t).hasDerivAt
  obtain ⟨h1, h2⟩ := (Section05_03_07.hasDerivAt_arctan_and_arctan_inv_comp A hw).2 w0 hA
  obtain ⟨h3, e⟩ := Section05_03_07.inv_cosh_sq_div_one_add_tanh_sq F h0 h1
  have h4 := F.sech_of _ h3
  rw [e] at h2
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul h2).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => _, _, fun _ _ => rfl, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [h4, hm1, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hT, hA, w0, hm1, m1, f0, mul_eq_zero, or_self, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · field_simp
    ring

theorem rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.heads rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.heads], fun E _ => rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.heads rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction.heads]) (fun E _ => branchCutsAreThin_arctan_of_deriv fun env hc t ht => by
      simp only [rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨hm, ⟨hT, w0⟩, hA⟩ := ht
      obtain ⟨m1, f0, b0⟩ := hc
      have R := ExponentialRatioInArctanByParts.tanh hT
      have hw := R.hasDerivAt 0 1
      simp only [zero_add, one_mul] at hw
      have h0 := R.slope_ne one_ne_zero (mul_ne_zero two_ne_zero b0)
      exact ⟨_, ⟨hT, w0⟩, hw.fun_inv w0, div_ne_zero (neg_ne_zero.2 h0) (pow_ne_zero 2 w0)⟩)
    fun E _ => rubi05_03_07Rule050LinearPowerTimesArccotOfTanhReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (TrigAndExpLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

theorem rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction_holds_of_laws (L : InterpretationLaws I P) (F : TrigAndExpLaws I) (A : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.x rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.conditions rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.body rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.result rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, ⟨hT, w0⟩, hA⟩ := ht
  obtain ⟨m1, f0, -⟩ := hc
  have h0 := F.coth_ne _ hT
  have hw := hasDerivAt_fun_comp (f := fun v => env "a" + env "b" * v) (Section05_03_07.hasDerivAt_coth F h0) (hasStrictDerivAt_affine (env "a") (env "b") t).hasDerivAt
  obtain ⟨h1, h2⟩ := (Section05_03_07.hasDerivAt_arctan_and_arctan_inv_comp A hw).2 w0 hA
  obtain ⟨h3, e⟩ := Section05_03_07.inv_sinh_sq_div_one_add_coth_sq F h0 h1
  have h4 := F.sech_of _ h3
  rw [e] at h2
  have hm1 : P.powDefined (env "e" + env "f" * t) (env "m" + 1) := by simpa using L.pow.shift_defined _ _ 1 hm
  have hU := L.hasDerivAt_pow_comp (p := env "m" + 1) (hasStrictDerivAt_affine (env "e") (env "f") t).hasDerivAt (.inr hm1)
  rw [add_neg_cancel_right] at hU
  have hAU := (hU.fun_mul h2).mul_const (env "f" * (env "m" + 1))⁻¹
  refine ⟨_, fun _ => -1 * (env "b" * (env "f" * (env "m" + 1))⁻¹), _, fun _ _ => by ring, hAU, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [h4, hm1, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · simp only [hT, hA, w0, hm1, m1, f0, mul_eq_zero, or_self, ne_eq, true_and, and_true, not_false_eq_true, and_self]
  · field_simp
    ring

theorem rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.heads rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.heads], fun E _ => rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.heads rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction.heads]) (fun E _ => branchCutsAreThin_arctan_of_deriv fun env hc t ht => by
      simp only [rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨hm, ⟨hT, w0⟩, hA⟩ := ht
      obtain ⟨m1, f0, b0⟩ := hc
      have R := ExponentialRatioInArctanByParts.coth hT
      have hw := R.hasDerivAt 0 1
      simp only [zero_add, one_mul] at hw
      have h0 := R.slope_ne one_ne_zero (mul_ne_zero two_ne_zero b0)
      exact ⟨_, ⟨hT, w0⟩, hw.fun_inv w0, div_ne_zero (neg_ne_zero.2 h0) (pow_ne_zero 2 w0)⟩)
    fun E _ => rubi05_03_07Rule052LinearPowerTimesArccotOfCothReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (TrigAndExpLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
