module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.PowerWeight
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: the substitution `y = c x^n`, for every exponent, over ℝ and over ℂ off the cut of `ln(c x^n)` -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem Section06_07_08.logarithmPower_realWithHeads (E : HeadInterpretation ℝ) : LogarithmPower (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) :=
  ⟨LogarithmPower.real.defined, LogarithmPower.real.exp_ln⟩

theorem Section06_07_08.logarithmPower_complexAwayFromLogCut (E : HeadInterpretation ℂ) : LogarithmPower (complexAwayFromLogCut E) (powerAwayFromLogCut E) :=
  ⟨fun _ _ h => .inl h, fun u q h => (Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero h) q).trans
    (by rw [mul_comm]; rfl)⟩

/-- Where `ln u` is defined, a power of `u` is an exponential. -/
theorem Section06_07_08.pow_eq_exp_mul_ln {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (X : LogarithmPower I P)
    {u : 𝕜} (p : 𝕜) (h : I.lnDefined u) : P.powDefined u p ∧ P.pow u p = I.exp (p * I.ln u) :=
  ⟨X.defined u p h, X.exp_ln u p h⟩

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution.conditions rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution.body rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution.result rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution.integrals rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution_holds_of_laws (.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution])
      (by simp [rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (Section06_07_08.logarithmPower_complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution.conditions rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution.body rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution.result rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution.integrals rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution_holds_of_laws (.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution])
      (by simp [rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (Section06_07_08.logarithmPower_complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution.conditions rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution.body rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution.result rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution.integrals rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution_holds_of_laws (.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution])
      (by simp [rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (Section06_07_08.logarithmPower_complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution.conditions rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution.body rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution.result rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution.integrals rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution_holds_of_laws (.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution])
      (by simp [rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (Section06_07_08.logarithmPower_complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution.conditions rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution.body rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution.result rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution.integrals rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution_holds_of_laws (.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution])
      (by simp [rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (Section06_07_08.logarithmPower_complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution.conditions rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution.body rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution.result rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution.integrals rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution_holds_of_laws (.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution])
      (by simp [rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (Section06_07_08.logarithmPower_complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution.conditions rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution.body rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution.result rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution.integrals rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution_holds_of_laws (.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution])
      (by simp [rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (Section06_07_08.logarithmPower_complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution.conditions rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution.body rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution.result rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution.integrals rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution_holds_of_laws (.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution])
      (by simp [rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (Section06_07_08.logarithmPower_complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution.conditions rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution.body rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution.result rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution.integrals rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution_holds_of_laws (.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution])
      (by simp [rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (Section06_07_08.logarithmPower_complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution.conditions rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution.body rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution.result rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution.integrals rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (by decide) (by decide)⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution_holds_of_laws (.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution])
      (by simp [rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (Section06_07_08.logarithmPower_complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution.conditions rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution.body rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution.result rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution.integrals rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution_holds_of_laws (.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution])
      (by simp [rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (Section06_07_08.logarithmPower_complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).alg

theorem rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) (X : LogarithmPower I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution.conditions rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution.body rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution.result rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution.integrals rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution.substs :=
  LogarithmicWeightSubstitution.power K X A (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_of_getElem? (i := 0) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_of_getElem? (i := 1) rfl)))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_of_getElem? (i := 2) rfl)))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)

theorem rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution.heads], fun E _ => rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution_holds_of_laws (.realWithHeads E) (Section06_07_08.logarithmPower_realWithHeads E) (PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution.heads rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution.heads])
    (fun _ _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution])
      (by simp [rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution]) (by decide) (by decide))
    fun E _ => rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow (Section06_07_08.logarithmPower_complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E).alg

end

end OSR.Rubi
