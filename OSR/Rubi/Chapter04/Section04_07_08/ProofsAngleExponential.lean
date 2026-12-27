module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_08.StatedAngleExponential
public import OSR.Toolkit.BranchCutLogarithm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ImaginaryLogarithmFactor

@[expose] public section

/-! # Rubi section 4.7.8: trigonometric functions of `a + b ln x` in terms of powers of `x` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.integrals := by
  have hι : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (InterpretationLaws.complex_away_from_log_cut E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (complexAwayFromLogCut E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (powerAwayFromLogCut E).powDefined x q := fun _ => .inl h1
  obtain ⟨h4, h5⟩ := tan_eq_powers a b d h1 ((InterpretationLaws.complex_away_from_log_cut E).fn.tan_ne _ h2)
  have h6 : (Complex.I + -1 * Complex.I * Complex.exp (2 * Complex.I * a * d) *
      (powerAwayFromLogCut E).pow x (2 * Complex.I * b * d)) * (1 + Complex.exp (2 * Complex.I * a * d) *
      (powerAwayFromLogCut E).pow x (2 * Complex.I * b * d))⁻¹ =
      (complexAwayFromLogCut E).tan (d * (a + b * Complex.log x)) := h5.trans ((InterpretationLaws.complex_away_from_log_cut E).fn.tan_eq _).symm
  rw [h6]
  exact ⟨⟨⟨hx _, hx _, h4⟩, h3⟩, rfl⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) rubi04_07_08Rule029PowerOfTanOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut

theorem rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.integrals := by
  have hι : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (InterpretationLaws.complex_away_from_log_cut E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (complexAwayFromLogCut E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (powerAwayFromLogCut E).powDefined x q := fun _ => .inl h1
  obtain ⟨h4, h5⟩ := cot_eq_powers a b d h1 ((InterpretationLaws.complex_away_from_log_cut E).fn.cot_ne _ h2)
  have h6 : (-1 * Complex.I + -1 * Complex.I * Complex.exp (2 * Complex.I * a * d) *
      (powerAwayFromLogCut E).pow x (2 * Complex.I * b * d)) * (1 + -1 * Complex.exp (2 * Complex.I * a * d) *
      (powerAwayFromLogCut E).pow x (2 * Complex.I * b * d))⁻¹ =
      (complexAwayFromLogCut E).fn .cot (d * (a + b * Complex.log x)) := h5.trans ((InterpretationLaws.complex_away_from_log_cut E).fn.cot_eq _).symm
  rw [h6]
  exact ⟨⟨⟨hx _, hx _, h4⟩, h3⟩, rfl⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) rubi04_07_08Rule030PowerOfCotOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut

theorem rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.integrals := by
  have hι : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (InterpretationLaws.complex_away_from_log_cut E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (complexAwayFromLogCut E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (powerAwayFromLogCut E).powDefined x q := fun _ => .inl h1
  obtain ⟨h4, h5⟩ := tan_eq_powers a b d h1 ((InterpretationLaws.complex_away_from_log_cut E).fn.tan_ne _ h2)
  have h6 : (Complex.I + -1 * Complex.I * Complex.exp (2 * Complex.I * a * d) *
      (powerAwayFromLogCut E).pow x (2 * Complex.I * b * d)) * (1 + Complex.exp (2 * Complex.I * a * d) *
      (powerAwayFromLogCut E).pow x (2 * Complex.I * b * d))⁻¹ =
      (complexAwayFromLogCut E).tan (d * (a + b * Complex.log x)) := h5.trans ((InterpretationLaws.complex_away_from_log_cut E).fn.tan_eq _).symm
  rw [h6]
  exact ⟨⟨h0, ⟨hx _, hx _, h4⟩, h3⟩, rfl⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) rubi04_07_08Rule033XPowerTimesPowerOfTanOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut

theorem rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.integrals := by
  have hι : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (InterpretationLaws.complex_away_from_log_cut E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (complexAwayFromLogCut E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (powerAwayFromLogCut E).powDefined x q := fun _ => .inl h1
  obtain ⟨h4, h5⟩ := cot_eq_powers a b d h1 ((InterpretationLaws.complex_away_from_log_cut E).fn.cot_ne _ h2)
  have h6 : (-1 * Complex.I + -1 * Complex.I * Complex.exp (2 * Complex.I * a * d) *
      (powerAwayFromLogCut E).pow x (2 * Complex.I * b * d)) * (1 + -1 * Complex.exp (2 * Complex.I * a * d) *
      (powerAwayFromLogCut E).pow x (2 * Complex.I * b * d))⁻¹ =
      (complexAwayFromLogCut E).fn .cot (d * (a + b * Complex.log x)) := h5.trans ((InterpretationLaws.complex_away_from_log_cut E).fn.cot_eq _).symm
  rw [h6]
  exact ⟨⟨h0, ⟨hx _, hx _, h4⟩, h3⟩, rfl⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) rubi04_07_08Rule034XPowerTimesPowerOfCotOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut

theorem rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.integrals := by
  have hι : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (InterpretationLaws.complex_away_from_log_cut E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (complexAwayFromLogCut E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (powerAwayFromLogCut E).powDefined x q := fun _ => .inl h1
  obtain ⟨k, rfl⟩ := hc
  have h8 := (InterpretationLaws.complex_away_from_log_cut E).fn.sec_ne _ h2
  obtain ⟨h4, h5⟩ := sec_zpow_eq_powers a b d k h1 h8
  have q1 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (v := 1 + Complex.exp (2 * Complex.I * a * d) *
    (powerAwayFromLogCut E).pow x (2 * Complex.I * b * d)) (e := (k : ℂ)) k h4 rfl rfl
  have q2 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q3 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k ((InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero _ _ h3) rfl rfl
  rw [q1.2, q2.2, q3.2, (InterpretationLaws.complex_away_from_log_cut E).fn.sec_eq]
  exact ⟨⟨hx _, ⟨hx _, q1.1⟩, zpow_ne_zero k h4⟩, q2.1, h5⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) rubi04_07_08Rule037PowerOfSecOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut

theorem rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.integrals := by
  have hι : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (InterpretationLaws.complex_away_from_log_cut E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (complexAwayFromLogCut E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (powerAwayFromLogCut E).powDefined x q := fun _ => .inl h1
  obtain ⟨k, rfl⟩ := hc
  have h8 := (InterpretationLaws.complex_away_from_log_cut E).fn.csc_ne _ h2
  obtain ⟨h4, h5⟩ := csc_zpow_eq_powers a b d k h1 h8
  have q1 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (v := 1 + -1 * Complex.exp (2 * Complex.I * a * d) *
    (powerAwayFromLogCut E).pow x (2 * Complex.I * b * d)) (e := (k : ℂ)) k h4 rfl rfl
  have q2 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (v := -2 * Complex.I) (e := (k : ℂ)) k (mul_ne_zero (by norm_num) Complex.I_ne_zero) rfl rfl
  have q3 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k ((InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero _ _ h3) rfl rfl
  rw [q1.2, q2.2, q3.2, (InterpretationLaws.complex_away_from_log_cut E).fn.csc_eq]
  exact ⟨⟨hx _, ⟨hx _, q1.1⟩, zpow_ne_zero k h4⟩, q2.1, h5⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) rubi04_07_08Rule038PowerOfCscOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut

theorem rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.integrals := by
  have hι : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (InterpretationLaws.complex_away_from_log_cut E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (complexAwayFromLogCut E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (powerAwayFromLogCut E).powDefined x q := fun _ => .inl h1
  obtain ⟨k, rfl⟩ := hc
  have h8 := (InterpretationLaws.complex_away_from_log_cut E).fn.sec_ne _ h2
  obtain ⟨h4, h5⟩ := sec_zpow_eq_powers a b d k h1 h8
  have q1 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (v := 1 + Complex.exp (2 * Complex.I * a * d) *
    (powerAwayFromLogCut E).pow x (2 * Complex.I * b * d)) (e := (k : ℂ)) k h4 rfl rfl
  have q2 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q3 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k ((InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero _ _ h3) rfl rfl
  rw [q1.2, q2.2, q3.2, (InterpretationLaws.complex_away_from_log_cut E).fn.sec_eq]
  exact ⟨⟨⟨h0, hx _⟩, ⟨hx _, q1.1⟩, zpow_ne_zero k h4⟩, q2.1, by
    have h9 := congrArg ((powerAwayFromLogCut E).pow (e * x) m * ·) h5
    refine Eq.trans ?_ h9
    change _ * (_ * _ * _) = _ * (_ * (_ * _))
    simp only [show ∀ u q, (powerAwayFromLogCut E).pow u q = u ^ q from fun _ _ => rfl]
    ring⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) rubi04_07_08Rule043XPowerTimesPowerOfSecOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut

theorem rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.integrals := by
  have hι : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine (InterpretationLaws.complex_away_from_log_cut E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, hι, hιd] at hc hF ⊢
  simp only [show ∀ u, (complexAwayFromLogCut E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, ⟨h1, h2⟩, h3⟩ := hF
  have hx : ∀ q, (powerAwayFromLogCut E).powDefined x q := fun _ => .inl h1
  obtain ⟨k, rfl⟩ := hc
  have h8 := (InterpretationLaws.complex_away_from_log_cut E).fn.csc_ne _ h2
  obtain ⟨h4, h5⟩ := csc_zpow_eq_powers a b d k h1 h8
  have q1 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (v := 1 + -1 * Complex.exp (2 * Complex.I * a * d) *
    (powerAwayFromLogCut E).pow x (2 * Complex.I * b * d)) (e := (k : ℂ)) k h4 rfl rfl
  have q2 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (v := -2 * Complex.I) (e := (k : ℂ)) k (mul_ne_zero (by norm_num) Complex.I_ne_zero) rfl rfl
  have q3 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k ((InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero _ _ h3) rfl rfl
  rw [q1.2, q2.2, q3.2, (InterpretationLaws.complex_away_from_log_cut E).fn.csc_eq]
  exact ⟨⟨⟨h0, hx _⟩, ⟨hx _, q1.1⟩, zpow_ne_zero k h4⟩, q2.1, by
    have h9 := congrArg ((powerAwayFromLogCut E).pow (e * x) m * ·) h5
    refine Eq.trans ?_ h9
    change _ * (_ * _ * _) = _ * (_ * (_ * _))
    simp only [show ∀ u q, (powerAwayFromLogCut E).pow u q = u ^ q from fun _ _ => rfl]
    ring⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) rubi04_07_08Rule044XPowerTimesPowerOfCscOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut

theorem rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.integrals := by
  refine (InterpretationLaws.complex_away_from_log_cut E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  simp only [show ∀ u, (complexAwayFromLogCut E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨h1, h3⟩ := hF
  have hx : ∀ q, (powerAwayFromLogCut E).powDefined x q := fun _ => .inl h1
  obtain ⟨⟨k, rfl⟩, hq⟩ := hc
  have hm : (1 : ℂ) ≠ 0 := one_ne_zero
  have hq2 : (b * d * k) ^ 2 = -1 ^ 2 := by linear_combination hq
  have hbdk : b * d * k ≠ 0 := fun h => by
    rw [h] at hq2
    exact pow_ne_zero 2 hm (by linear_combination hq2)
  have hk := right_ne_zero_of_mul hbdk
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hD := exp_mul_cpow_add_eq_two_mul_cos E (a := a) (b := b) (d := d) (M := 1) hk hm (by linear_combination hq) h1
  simp only [inv_one, mul_one] at hD
  have h6 : Complex.exp (a * b * d ^ 2 * k) * (powerAwayFromLogCut E).pow x (-1 * (k : ℂ)⁻¹) +
      -1 * Complex.exp (-1 * a * b * d ^ 2 * k) * (powerAwayFromLogCut E).pow x (1 * (k : ℂ)⁻¹) =
      2 * b * d * k * Complex.sin (d * (a + b * Complex.log x)) := by
    have h7 := hD.1
    simp only [one_mul] at h7 ⊢
    exact h7
  have hS : Complex.sin (d * (a + b * Complex.log x)) ≠ 0 := (InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero _ _ h3
  have hc0 : 2 * b * d * k ≠ 0 := (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) hd) hk)
  have q1 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q2 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hb rfl rfl
  have q3 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hd rfl rfl
  have q4 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hk rfl rfl
  have q5 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k (mul_ne_zero hc0 hS) rfl rfl
  have q6 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hS rfl rfl
  rw [h6, q1.2, q2.2, q3.2, q4.2, q5.2, q6.2]
  refine ⟨⟨⟨⟨hk, hx _⟩, hk, hx _⟩, q5.1⟩, ⟨⟨⟨⟨q1.1, q2.1⟩, q3.1⟩, q4.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero k two_ne_zero) (zpow_ne_zero k hb))
    (zpow_ne_zero k hd)) (zpow_ne_zero k hk)⟩, ?_⟩
  have a1 := zpow_ne_zero k (two_ne_zero (α := ℂ))
  have a2 := zpow_ne_zero k hb
  have a3 := zpow_ne_zero k hd
  have a4 := zpow_ne_zero k hk
  simp only [mul_zpow, inv_zpow]
  field_simp

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) rubi04_07_08Rule005PowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut

theorem rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.integrals := by
  refine (InterpretationLaws.complex_away_from_log_cut E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  simp only [show ∀ u, (complexAwayFromLogCut E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  obtain ⟨h1, h3⟩ := hF
  have hx : ∀ q, (powerAwayFromLogCut E).powDefined x q := fun _ => .inl h1
  obtain ⟨⟨k, rfl⟩, hq⟩ := hc
  have hm : (1 : ℂ) ≠ 0 := one_ne_zero
  have hq2 : (b * d * k) ^ 2 = -1 ^ 2 := by linear_combination hq
  have hbdk : b * d * k ≠ 0 := fun h => by
    rw [h] at hq2
    exact pow_ne_zero 2 hm (by linear_combination hq2)
  have hk := right_ne_zero_of_mul hbdk
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hD := exp_mul_cpow_add_eq_two_mul_cos E (a := a) (b := b) (d := d) (M := 1) hk hm (by linear_combination hq) h1
  simp only [inv_one, mul_one] at hD
  have h6 : Complex.exp (a * b * d ^ 2 * k) * (powerAwayFromLogCut E).pow x (-1 * (k : ℂ)⁻¹) +
      Complex.exp (-1 * a * b * d ^ 2 * k) * (powerAwayFromLogCut E).pow x (1 * (k : ℂ)⁻¹) =
      (2 : ℂ) * Complex.cos (d * (a + b * Complex.log x)) := by
    have h7 := hD.2
    simp only [one_mul] at h7 ⊢
    exact h7
  have hS : Complex.cos (d * (a + b * Complex.log x)) ≠ 0 := (InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero _ _ h3
  have hc0 : (2 : ℂ) ≠ 0 := two_ne_zero
  have q1 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q5 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k (mul_ne_zero hc0 hS) rfl rfl
  have q6 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hS rfl rfl
  rw [h6, q1.2, q5.2, q6.2]
  refine ⟨⟨⟨⟨hk, hx _⟩, hk, hx _⟩, q5.1⟩, ⟨q1.1, zpow_ne_zero k two_ne_zero⟩, ?_⟩
  have a1 := zpow_ne_zero k (two_ne_zero (α := ℂ))
  simp only [mul_zpow, inv_zpow]
  field_simp

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) rubi04_07_08Rule006PowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut

theorem rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.integrals := by
  refine (InterpretationLaws.complex_away_from_log_cut E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  simp only [show ∀ u, (complexAwayFromLogCut E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, h1, h3⟩ := hF
  have hx : ∀ q, (powerAwayFromLogCut E).powDefined x q := fun _ => .inl h1
  obtain ⟨⟨k, rfl⟩, hq, hm⟩ := hc
  have hq2 : (b * d * k) ^ 2 = -(m + 1) ^ 2 := by linear_combination hq
  have hbdk : b * d * k ≠ 0 := fun h => by
    rw [h] at hq2
    exact pow_ne_zero 2 hm (by linear_combination hq2)
  have hk := right_ne_zero_of_mul hbdk
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hD := exp_mul_cpow_add_eq_two_mul_cos E (a := a) (b := b) (d := d) (M := (m + 1)) hk hm (by linear_combination hq) h1
  have h6 : Complex.exp (a * b * d ^ 2 * k * (m + 1)⁻¹) * (powerAwayFromLogCut E).pow x (-1 * (m + 1) * (k : ℂ)⁻¹) +
      -1 * Complex.exp (-1 * a * b * d ^ 2 * k * (m + 1)⁻¹) * (powerAwayFromLogCut E).pow x ((m + 1) * (k : ℂ)⁻¹) =
      2 * b * d * k * (m + 1)⁻¹ * Complex.sin (d * (a + b * Complex.log x)) := by
    exact hD.1
  have hS : Complex.sin (d * (a + b * Complex.log x)) ≠ 0 := (InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero _ _ h3
  have hc0 : 2 * b * d * k * (m + 1)⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hb) hd) hk) (inv_ne_zero hm)
  have q1 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q2 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hb rfl rfl
  have q3 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hd rfl rfl
  have q4 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hk rfl rfl
  have q7 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hm rfl rfl
  have q5 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k (mul_ne_zero hc0 hS) rfl rfl
  have q6 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hS rfl rfl
  rw [h6, q1.2, q2.2, q3.2, q4.2, q7.2, q5.2, q6.2]
  refine ⟨⟨h0, ⟨⟨hm, hk, hx _⟩, hm, hk, hx _⟩, q5.1⟩, ⟨q7.1, ⟨⟨⟨⟨q1.1, q2.1⟩, q3.1⟩, q4.1⟩, mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero k two_ne_zero) (zpow_ne_zero k hb))
    (zpow_ne_zero k hd)) (zpow_ne_zero k hk)⟩⟩, ?_⟩
  have a1 := zpow_ne_zero k (two_ne_zero (α := ℂ))
  have a2 := zpow_ne_zero k hb
  have a3 := zpow_ne_zero k hd
  have a4 := zpow_ne_zero k hk
  have a5 := zpow_ne_zero k hm
  simp only [mul_zpow, inv_zpow]
  field_simp

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) rubi04_07_08Rule017XPowerTimesPowerOfSinOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut

theorem rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads) :
    ReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) "x" rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.conditions rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.body rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.result rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.integrals := by
  refine (InterpretationLaws.complex_away_from_log_cut E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  simp only [show ∀ u, (complexAwayFromLogCut E).exp u = Complex.exp u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).ln u = Complex.log u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).sin u = Complex.sin u from fun _ => rfl,
    show ∀ u, (complexAwayFromLogCut E).cos u = Complex.cos u from fun _ => rfl] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p, env "e" = e, env "m" = m at *
  obtain ⟨h0, h1, h3⟩ := hF
  have hx : ∀ q, (powerAwayFromLogCut E).powDefined x q := fun _ => .inl h1
  obtain ⟨⟨k, rfl⟩, hq, hm⟩ := hc
  have hq2 : (b * d * k) ^ 2 = -(m + 1) ^ 2 := by linear_combination hq
  have hbdk : b * d * k ≠ 0 := fun h => by
    rw [h] at hq2
    exact pow_ne_zero 2 hm (by linear_combination hq2)
  have hk := right_ne_zero_of_mul hbdk
  have hd := right_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hbdk)
  have hD := exp_mul_cpow_add_eq_two_mul_cos E (a := a) (b := b) (d := d) (M := (m + 1)) hk hm (by linear_combination hq) h1
  have h6 : Complex.exp (a * b * d ^ 2 * k * (m + 1)⁻¹) * (powerAwayFromLogCut E).pow x (-1 * (m + 1) * (k : ℂ)⁻¹) +
      Complex.exp (-1 * a * b * d ^ 2 * k * (m + 1)⁻¹) * (powerAwayFromLogCut E).pow x ((m + 1) * (k : ℂ)⁻¹) =
      (2 : ℂ) * Complex.cos (d * (a + b * Complex.log x)) := by
    exact hD.2
  have hS : Complex.cos (d * (a + b * Complex.log x)) ≠ 0 := (InterpretationLaws.complex_away_from_log_cut E).pow.ne_zero _ _ h3
  have hc0 : (2 : ℂ) ≠ 0 := two_ne_zero
  have q1 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (v := (2 : ℂ)) (e := (k : ℂ)) k two_ne_zero rfl rfl
  have q5 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k (mul_ne_zero hc0 hS) rfl rfl
  have q6 := (InterpretationLaws.complex_away_from_log_cut E).pow_eq_of_zpow_eq (e := (k : ℂ)) k hS rfl rfl
  rw [h6, q1.2, q5.2, q6.2]
  refine ⟨⟨h0, ⟨⟨hm, hk, hx _⟩, hm, hk, hx _⟩, q5.1⟩, ⟨q1.1, zpow_ne_zero k two_ne_zero⟩, ?_⟩
  have a1 := zpow_ne_zero k (two_ne_zero (α := ℂ))
  simp only [mul_zpow, inv_zpow]
  field_simp

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) rubi04_07_08Rule018XPowerTimesPowerOfCosOfLinearInLogRewritingAwayFromBranchCuts_holds_complex_away_from_log_cut

end OSR.Rubi
