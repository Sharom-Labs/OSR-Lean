module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_03_05.StatedRules001To020
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AffineSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.5: the substitution y = c + d x, over ℝ and over ℂ -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope : CalculusRule := { rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitution with
  id := "integration.rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:1"
  conditions := [.ne (.var "d") (.int 0)] }

def rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.heads : List HeadSemantics := []

theorem rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.x rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.conditions rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.body rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.result rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.integrals rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc hb v => .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
      (.var rfl) (by decide)

theorem rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.heads rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.heads], fun E _ => rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.heads rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope.heads], fun E _ => rubi05_03_05Rule001PowerOfLinearInArctanOfLinearSubstitutionWithNonzeroSlope_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

def rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope : CalculusRule := { rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitution with
  id := "integration.rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.5 u (a+b arctan(c+d x))^p:2"
  conditions := [.ne (.var "d") (.int 0)] }

def rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.heads : List HeadSemantics := []

theorem rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.x rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.conditions rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.body rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.result rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.integrals rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc hb v => .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow .of_linear_substitution (.int _) (by decide)))))
      (.var rfl) (by decide)

theorem rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.heads rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.heads], fun E _ => rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.heads rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope.heads], fun E _ => rubi05_03_05Rule002PowerOfLinearInArccotOfLinearSubstitutionWithNonzeroSlope_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

end OSR.Rubi
