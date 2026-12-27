module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules128To149WithLogarithmsAndGeneralForms
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules150To161WithLogarithmsOfQuadraticBinomialAndX
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanhParts
import OSR.Toolkit.CutThinQuadratic
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: integration by parts with `d + e ln(f + g x²)` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.conditions rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.body rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.result rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic_binomial lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g", fun _ => -1 * env "b" * env "c", _, fun v z₁ z₂ => by ring,
    ((hasDerivAt_id' t).fun_mul t2).fun_mul t1, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  field_simp
  ring

theorem rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.heads rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.heads rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.heads])
    (fun E _ env hc t hF => frequently_quadratic_off_branch_cut (by decide) (by
      have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01] at hc
      read_rule at hc
      exact hc) hF)
    fun E _ => rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.conditions rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.body rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.result rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic_binomial lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g", fun _ => -1 * env "b" * env "c", _, fun v z₁ z₂ => by ring,
    ((hasDerivAt_id' t).fun_mul t2).fun_mul t1, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  field_simp
  ring

theorem rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.heads rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.heads], fun E _ => rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.heads rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.heads])
    (fun E _ env hc t hF => frequently_quadratic_off_branch_cut (by decide) (by
      have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction] at hc
      read_rule at hc
      exact hc) hF)
    fun E _ => rubi07_03_04Rule146LinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.conditions rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.body rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.result rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic_binomial lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g", fun _ => -1 * env "b" * env "c", _, fun v z₁ z₂ => by ring,
    ((hasDerivAt_id' t).fun_mul t2).fun_mul t1, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  field_simp
  ring

theorem rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.heads rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.heads], fun E _ => rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.heads rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.heads])
    (fun E _ env hc t hF => frequently_quadratic_off_branch_cut (by decide) (by
      have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction] at hc
      read_rule at hc
      exact hc) hF)
    fun E _ => rubi07_03_04Rule147LinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.conditions rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.body rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.result rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic_binomial lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨m1, -⟩ := hc
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3, x4, x5⟩ := pow_add_one_and_pow_add_two L hx
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹, fun _ => -1 * env "b" * env "c" * (env "m" + 1)⁻¹, _,
    fun v z₁ z₂ => by ring, ((x5.fun_mul t2).fun_mul t1).mul_const (env "m" + 1)⁻¹, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [x3, x4]
  generalize P.pow t (env "m") = X
  field_simp
  ring

theorem rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.heads rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.heads rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01.heads])
    (fun E _ env hc t hF => frequently_quadratic_off_branch_cut (by decide) (by
      have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01] at hc
      read_rule at hc
      exact hc.2) hF)
    fun E _ => rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.conditions rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.body rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.result rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic_binomial lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨m1, -⟩ := hc
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3, x4, x5⟩ := pow_add_one_and_pow_add_two L hx
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹, fun _ => -1 * env "b" * env "c" * (env "m" + 1)⁻¹, _,
    fun v z₁ z₂ => by ring, ((x5.fun_mul t2).fun_mul t1).mul_const (env "m" + 1)⁻¹, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [x3, x4]
  generalize P.pow t (env "m") = X
  field_simp
  ring

theorem rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.heads rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.heads], fun E _ => rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.heads rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction.heads])
    (fun E _ env hc t hF => frequently_quadratic_off_branch_cut (by decide) (by
      have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction] at hc
      read_rule at hc
      exact hc.2) hF)
    fun E _ => rubi07_03_04Rule154XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArctanhReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.conditions rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.body rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.result rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic_binomial lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨m1, -⟩ := hc
  have hx : P.powDefined t (env "m") := by tauto
  obtain ⟨x1, x2, x3, x4, x5⟩ := pow_add_one_and_pow_add_two L hx
  refine ⟨_, fun _ => -1 * 2 * env "e" * env "g" * (env "m" + 1)⁻¹, fun _ => -1 * env "b" * env "c" * (env "m" + 1)⁻¹, _,
    fun v z₁ z₂ => by ring, ((x5.fun_mul t2).fun_mul t1).mul_const (env "m" + 1)⁻¹, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  rw [x3, x4]
  generalize P.pow t (env "m") = X
  field_simp
  ring

theorem rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.heads rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.heads], fun E _ => rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.heads rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction.heads])
    (fun E _ env hc t hF => frequently_quadratic_off_branch_cut (by decide) (by
      have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction] at hc
      read_rule at hc
      exact hc.2) hF)
    fun E _ => rubi07_03_04Rule155XPowerTimesLinearInLogOfQuadraticBinomialTimesLinearInArccothReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01.conditions rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01.body rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01.result rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic_binomial lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨hg', g0⟩ := hc
  have hg : env "g" = -(env "c" ^ 2 * env "f") := by linear_combination hg'
  have c0 : ¬env "c" = 0 := fun h => g0 (by rw [hg, h]; ring)
  have f0 : ¬env "f" = 0 := fun h => g0 (by rw [hg, h]; ring)
  have k0 : ¬2 * env "g" = 0 := mul_ne_zero two_ne_zero g0
  refine ⟨_, fun _ => env "b" * (env "c")⁻¹, fun _ => env "b" * env "c" * env "e", _, fun v z₁ z₂ => by ring,
    (((l2.fun_mul t2).fun_mul (t1.fun_pow 2)).mul_const (2 * env "g")⁻¹).fun_add
      ((((hasDerivAt_pow 2 t).const_mul (-1 * env "e")).fun_mul (t1.fun_pow 2)).mul_const (2 : 𝕜)⁻¹),
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  have eU : env "f" + env "g" * t ^ 2 = env "f" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [hg]; ring
  have h2 : ¬(2 : 𝕜) = 0 := two_ne_zero
  rw [eU] at l1 ⊢
  rw [hg]
  push_cast
  generalize I.ln _ = A
  generalize I.fn .arctanh _ = B
  generalize eW : 1 + -1 * env "c" ^ 2 * t ^ 2 = W at g4 ⊢
  field_simp
  rw [← eW]
  ring

theorem rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01.heads rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01.heads rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01.heads])
    (fun E _ env hc t hF => frequently_quadratic_off_branch_cut (by decide) (by
      have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01] at hc
      read_rule at hc
      exact .inl hc.2) hF)
    fun E _ => rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction.conditions rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction.body rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction.result rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic_binomial lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨hg', g0⟩ := hc
  have hg : env "g" = -(env "c" ^ 2 * env "f") := by linear_combination hg'
  have c0 : ¬env "c" = 0 := fun h => g0 (by rw [hg, h]; ring)
  have f0 : ¬env "f" = 0 := fun h => g0 (by rw [hg, h]; ring)
  have k0 : ¬2 * env "g" = 0 := mul_ne_zero two_ne_zero g0
  refine ⟨_, fun _ => env "b" * (env "c")⁻¹, fun _ => env "b" * env "c" * env "e", _, fun v z₁ z₂ => by ring,
    (((l2.fun_mul t2).fun_mul (t1.fun_pow 2)).mul_const (2 * env "g")⁻¹).fun_add
      ((((hasDerivAt_pow 2 t).const_mul (-1 * env "e")).fun_mul (t1.fun_pow 2)).mul_const (2 : 𝕜)⁻¹),
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  have eU : env "f" + env "g" * t ^ 2 = env "f" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [hg]; ring
  have h2 : ¬(2 : 𝕜) = 0 := two_ne_zero
  rw [eU] at l1 ⊢
  rw [hg]
  push_cast
  generalize I.ln _ = A
  generalize I.fn .arctanh _ = B
  generalize eW : 1 + -1 * env "c" ^ 2 * t ^ 2 = W at g4 ⊢
  field_simp
  rw [← eW]
  ring

theorem rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction.heads rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction.heads], fun E _ => rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction.heads rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction.heads])
    (fun E _ env hc t hF => frequently_quadratic_off_branch_cut (by decide) (by
      have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction] at hc
      read_rule at hc
      exact .inl hc.2) hF)
    fun E _ => rubi07_03_04Rule160XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArctanhReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction.conditions rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction.body rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction.result rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have hl : I.lnDefined (env "f" + env "g" * t ^ 2) := by tauto
  obtain ⟨l1, l2, l3⟩ := hasDerivAt_ln_quadratic_binomial lc hl
  have t1 := (hθ.const_mul (env "b")).const_add (env "a")
  have t2 := (l3.const_mul (env "e")).const_add (env "d")
  obtain ⟨hg', g0⟩ := hc
  have hg : env "g" = -(env "c" ^ 2 * env "f") := by linear_combination hg'
  have f0 : ¬env "f" = 0 := fun h => g0 (by rw [hg, h]; ring)
  have k0 : ¬2 * env "g" = 0 := mul_ne_zero two_ne_zero g0
  refine ⟨_, fun _ => env "b" * (env "c")⁻¹, fun _ => env "b" * env "c" * env "e", _, fun v z₁ z₂ => by ring,
    (((l2.fun_mul t2).fun_mul (t1.fun_pow 2)).mul_const (2 * env "g")⁻¹).fun_add
      ((((hasDerivAt_pow 2 t).const_mul (-1 * env "e")).fun_mul (t1.fun_pow 2)).mul_const (2 : 𝕜)⁻¹),
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, by tauto, ?_⟩
  beta_reduce
  have eU : env "f" + env "g" * t ^ 2 = env "f" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [hg]; ring
  have h2 : ¬(2 : 𝕜) = 0 := two_ne_zero
  rw [eU] at l1 ⊢
  rw [hg]
  push_cast
  generalize I.ln _ = A
  generalize I.fn .arctanh _ = B
  generalize eW : 1 + -1 * env "c" ^ 2 * t ^ 2 = W at g4 ⊢
  field_simp
  rw [← eW]
  ring

theorem rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction.heads rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction.heads], fun E _ => rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction.heads rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction.heads])
    (fun E _ env hc t hF => frequently_quadratic_off_branch_cut (by decide) (by
      have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction] at hc
      read_rule at hc
      exact .inl hc.2) hF)
    fun E _ => rubi07_03_04Rule161XTimesLinearInLogOfQuadraticBinomialTimesSquareOfLinearInArccothReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi
