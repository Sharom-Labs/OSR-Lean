module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_08.StatedOffLogarithmCut
public import OSR.Toolkit.PowerWeight
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.MonomialLogarithm

@[expose] public section

/-! # Rubi section 4.7.8: the substitution y = c x^n over ℂ, off the cut of ln(c x^n) -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.body rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.result rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts])
      (by simp [rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule011PowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogarithmPower.complex_away_from_log_cut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.body rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.result rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts])
      (by simp [rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule012PowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogarithmPower.complex_away_from_log_cut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.body rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.result rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts])
      (by simp [rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule023XPowerTimesPowerOfSinOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogarithmPower.complex_away_from_log_cut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.body rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.result rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts])
      (by simp [rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule024XPowerTimesPowerOfCosOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogarithmPower.complex_away_from_log_cut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.body rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.result rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts])
      (by simp [rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule031PowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogarithmPower.complex_away_from_log_cut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.body rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.result rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts])
      (by simp [rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule032PowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogarithmPower.complex_away_from_log_cut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.body rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.result rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts])
      (by simp [rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule035XPowerTimesPowerOfTanOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogarithmPower.complex_away_from_log_cut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.body rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.result rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts])
      (by simp [rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule036XPowerTimesPowerOfCotOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogarithmPower.complex_away_from_log_cut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.body rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.result rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts])
      (by simp [rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule041PowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogarithmPower.complex_away_from_log_cut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.body rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.result rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts])
      (by simp [rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule042PowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogarithmPower.complex_away_from_log_cut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.body rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.result rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts])
      (by simp [rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule047XPowerTimesPowerOfSecOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogarithmPower.complex_away_from_log_cut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.conditions rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.body rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.result rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.integrals rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts])
      (by simp [rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts]) (by decide) (by decide))
    fun E _ => rubi04_07_08Rule048XPowerTimesPowerOfCscOfLinearInLogOfXPowerSubstitutionAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (LogarithmPower.complex_away_from_log_cut E) (InterpretationLaws.complex_away_from_log_cut E).alg

end OSR.Rubi
