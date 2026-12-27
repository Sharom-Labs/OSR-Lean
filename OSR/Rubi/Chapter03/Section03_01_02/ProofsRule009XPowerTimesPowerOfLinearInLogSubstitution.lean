module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_02.StatedRules001To011
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: the substitution `ln (c x)` over ℂ off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- 3.1.2 #9 over `ℂ` where `c x` is not on the branch cut of the logarithm. -/
def rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionAwayFromBranchCuts : CalculusRule := {rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution with
  id := rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.id ++ "AwayFromBranchCuts"
  conditions := rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.conditions ++ [.ne (.var "c") (.int 0)]
  offCutComplex := [.app2 .mul (.var "c") (.var "x")]}

def rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionAwayFromBranchCuts.heads rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionAwayFromBranchCuts.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => substitutionHoldsForAllExponents_of_constant_factor_near (by decide) fun env H₀ => by
      have L := InterpretationLaws.complex_away_from_log_cut E
      have c1 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
      simp [ConditionHolds, TermIsDefined, exprValue] at c1
      obtain ⟨m, hm⟩ := c1
      refine ⟨((env "c") ^ (m + 1))⁻¹, fun v => Complex.log (env "c" * v), fun v hF => ?_⟩
      have hF := hF.self_of_nhds
      simp only [L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
      simp [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitutionAwayFromBranchCuts, rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, variableExpression, TermIsDefined, exprValue, Expr.closed,
        Toolkit.productExpression, powerExpression,
        aPlusBTimesExpression, logarithmOfCTimesX,
        mPlusOneExpression] at hF ⊢
      obtain ⟨-, h1, h2⟩ := hF
      have h0 := Complex.slitPlane_ne_zero h1
      have hc := left_ne_zero_of_mul h0
      have hv := right_ne_zero_of_mul h0
      have hp : ∀ u : ℂ, (powerAwayFromLogCut E).pow u (env "m" + 1) = u ^ (m + 1) := fun u => by
        rw [hm, show (m : ℂ) + 1 = ((m + 1 : ℤ) : ℂ) by push_cast; rfl]
        exact Complex.cpow_intCast u (m + 1)
      refine ⟨⟨h1, rfl⟩, fun F hE hx => ?_, h2, _,
        (Complex.hasStrictDerivAt_log h1).comp v ((hasStrictDerivAt_id v).const_mul _), ?_, ?_⟩
      · rw [hE "c" (by decide) (by decide), hE "m" (by decide) (by decide), hp]
        exact ⟨⟨.inr ⟨hc, m + 1, by rw [hm]; push_cast; rfl⟩, zpow_ne_zero _ hc⟩, rfl⟩
      · simp [hc, hv]
      · have e : (complexAwayFromLogCut E).exp ((env "m" + 1) * Complex.log (env "c" * v)) =
            env "c" ^ (m + 1) * (v ^ m * v) := by
          rw [hm, show (m : ℂ) + 1 = ((m + 1 : ℤ) : ℂ) by push_cast; rfl]
          refine (Complex.exp_int_mul _ _).trans ?_
          rw [Complex.exp_log h0, mul_zpow, zpow_add_one₀ hv]
        have ev : (powerAwayFromLogCut E).pow v (env "m") = v ^ m := by
          rw [hm]
          exact Complex.cpow_intCast v m
        have hC := zpow_ne_zero (m + 1) hc
        rw [e, ev]
        change v ^ m * (powerAwayFromLogCut E).pow (env "a" + env "b" * Complex.log (env "c" * v))
          (env "p") = _
        generalize (powerAwayFromLogCut E).pow _ _ = T
        generalize env "c" ^ (m + 1) = C at hC ⊢
        field_simp

end OSR.Rubi
