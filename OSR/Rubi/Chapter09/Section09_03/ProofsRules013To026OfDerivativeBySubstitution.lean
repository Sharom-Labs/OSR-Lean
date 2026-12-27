module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReadsDerivative
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: substitutions for an unknown function in powers -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution.conditions rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution.body rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution.result rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution.integrals rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_unknown_function_of_open_domain rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution]
    read_powers

theorem rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution.heads rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution.heads rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule013DerivativeTimesTwoPowersOfLinearInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution.conditions rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution.body rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution.result rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution.integrals rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_unknown_function_of_open_domain rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution]
    read_powers

theorem rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution.heads rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution.heads rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule014DerivativeTimesThreePowersOfLinearInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution.conditions rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution.body rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution.result rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution.integrals rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_unknown_function_of_open_domain rd (fun env => env "q1") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution]
    read_powers

theorem rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution.heads rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution.heads rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule015DerivativeTimesFourPowersOfLinearInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution.conditions rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution.body rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution.result rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution.integrals rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_unknown_function_of_open_domain rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution]
    read_powers

theorem rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution.heads rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution.heads rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule017DerivativeTimesPowerOfBinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution.conditions rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution.body rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution.result rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution.integrals rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_unknown_function_of_open_domain rd (fun env => env "q" * env "r") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution]
    read_powers

theorem rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution.heads rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution.heads rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule018DerivativeTimesFunctionPowerTimesPowerOfBinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution.conditions rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution.body rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution.result rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution.integrals rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_unknown_function_of_open_domain rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    have hn : env "n2" = 2 * env "n" := by tauto
    rw [hn] at h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution]
    read_powers

theorem rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution.heads rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution.heads rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule019DerivativeTimesPowerOfTrinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.conditions rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.body rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.result rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.integrals rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_unknown_function_of_open_domain rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    have hn : env "n2" = 2 * env "n" := by tauto
    rw [hn] at h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution]
    read_powers

theorem rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule020DerivativeTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.conditions rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.body rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.result rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.integrals rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_unknown_function_of_open_domain rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    have hn : env "n2" = 2 * env "n" := by tauto
    rw [hn] at h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution]
    read_powers

theorem rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule021DerivativeTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution.conditions rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution.body rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution.result rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution.integrals rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_unknown_function_of_open_domain rd (fun env => env "q" * env "r") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    have hn : env "n2" = 2 * env "n" := by tauto
    rw [hn] at h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution]
    read_powers

theorem rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution.heads rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution.heads rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule022DerivativeTimesFunctionPowerTimesPowerOfTrinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.conditions rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.body rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.result rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.integrals rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_unknown_function_of_open_domain rd (fun env => env "q" * env "r") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    have hn : env "n2" = 2 * env "n" := by tauto
    rw [hn] at h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution]
    read_powers

theorem rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule023DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfTrinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.conditions rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.body rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.result rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.integrals rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_unknown_function_of_open_domain rd (fun env => env "q" * env "r") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    have hn : env "n2" = 2 * env "n" := by tauto
    rw [hn] at h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution]
    read_powers

theorem rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule024DerivativeTimesFunctionPowerTimesBinomialInFunctionTimesPowerOfBinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution.conditions rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution.body rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution.result rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution.integrals rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_unknown_function_of_open_domain rd (fun env => env "q") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution]
    read_powers

theorem rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution.heads rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution.heads rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule025DerivativeTimesTwoPowersOfBinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution.conditions rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution.body rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution.result rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution.integrals rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution.substs := by
  refine L.substitution_holds_for_unknown_function_of_open_domain rd (fun env => env "q1") (fun env hc v h => ?_) (fun env w h => ?_) fun env v z h => ?_
  · rw [rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    exact ⟨by tauto, by tauto, by ring⟩
  · read_powers at h ⊢
    open_powers L
  · rw [rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution]
    read_powers

theorem rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution.heads rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution.heads rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule026DerivativeTimesThreePowersOfBinomialInFunctionSubstitution.heads]) hE)⟩

end

end OSR.Rubi
