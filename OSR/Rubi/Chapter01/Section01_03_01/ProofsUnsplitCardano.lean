module

public import OSR.Rubi.Chapter01.Section01_03_01.ProofsCardanoFactorsOffBranchCuts
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.DefinedCondition

@[expose] public section

/-! # Cardano factorization with no exponent split -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev unsplitCardano (u : Expr) : Expr := .app2 .mul cardanoWeight
  (.pow (.app2 .mul (.pow (.pow (.var "d") (.int 2)) (.int (-1)))
    (.app2 .mul (cardanoLinear u) (cardanoQuadratic u))) (.var "p"))

/-- Divide the two Cardano factors' product by d² before taking the original power. -/
def rubi01_03_01Rule015UnsplitCardanoFactors : CalculusRule :=
  { rubi01_03_01Rule015LinearPowerTimesCubicPowerRewriting with
    id := "integration.rubi01_03_01Rule015UnsplitCardanoFactors"
    conditions := [.ne (.var "d") (.int 0), .defined (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d"))
        (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2)))) (.pow (.int 3) (.int (-1))))]
    offCutReal := []
    offCutComplex := []
    result := .var "I1"
    integrals := [("I1", unsplitCardano (cardanoPrincipalRoot cardanoSquareRoot))] }

noncomputable def rubi01_03_01Rule015UnsplitCardanoFactors.heads : List HeadSemantics := []

private theorem cardano_unsplit_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (hlt : ∀ n : ℕ, 0 < n → I.lt 0 (n : 𝕜)) (u : Expr)
    (root_law : ∀ {env}, TermIsDefined I P env u → IsCardanoRoot I P env u) :
    ReductionHoldsForAllExponents I P "x" [.ne (.var "d") (.int 0), .defined u]
      (cardanoBody true) (.var "I1") [("I1", unsplitCardano u)] := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  have hv := L.definednessConditionsHold_of_allConditionsHold env _ hc
  have hd : env "d" ≠ 0 := by simpa [ConditionHolds, exprValue] using hc.1.2.2
  obtain ⟨forms, -, -, value⟩ := cardano_factor_values L hlt (root_law hv.1)
  have d2 := pow_ne_zero 2 hd
  have eq := congrArg ((env "d" ^ 2)⁻¹ * ·) (value x)
  simp only [← mul_assoc, inv_mul_cancel₀ d2, one_mul] at eq
  simp only [mul_assoc] at eq
  have hp := cardanoBody_powDefined (w := true) hF
  simp only [unsplitCardano, cardanoBody, TermIsDefined, exprValue, Function.update_of_ne (by decide : "d" ≠ "x"),
    Function.update_of_ne (by decide : "p" ≠ "x"), Int.cast_two, Int.cast_neg, Int.cast_one,
    zpow_neg_one, zpow_ofNat, eq] at hF ⊢
  exact ⟨⟨hF.1, ⟨⟨⟨trivial, fun _ => hd⟩, fun _ => d2⟩, forms x⟩, trivial, Or.inr hp⟩, rfl⟩

theorem rubi01_03_01Rule015UnsplitCardanoFactors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule015UnsplitCardanoFactors.heads rubi01_03_01Rule015UnsplitCardanoFactors .real :=
  ⟨by simp [rubi01_03_01Rule015UnsplitCardanoFactors.heads, AllHeadsHaveMeaning], fun E _ =>
    cardano_unsplit_holds (InterpretationLaws.realWithHeads E) (fun n hn => Nat.cast_pos.2 hn) _
      (isCardanoRoot_principal (InterpretationLaws.realWithHeads E)
        (isDiscriminantRoot_sqrt (InterpretationLaws.realWithHeads E)))⟩

theorem rubi01_03_01Rule015UnsplitCardanoFactors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule015UnsplitCardanoFactors.heads rubi01_03_01Rule015UnsplitCardanoFactors .complex :=
  ⟨by simp [rubi01_03_01Rule015UnsplitCardanoFactors.heads, AllHeadsHaveMeaning], fun E _ =>
    cardano_unsplit_holds (InterpretationLaws.complexWithHeads E) (fun n hn => by
      refine ⟨?_, ?_, ?_⟩ <;> simp [hn]) _
      (isCardanoRoot_principal (InterpretationLaws.complexWithHeads E)
        (isDiscriminantRoot_sqrt (InterpretationLaws.complexWithHeads E)))⟩

/-- The opposite real cube root also factors the cubic when the written root is on its cut. -/
def rubi01_03_01Rule015UnsplitOppositeCardanoFactors : CalculusRule :=
  { rubi01_03_01Rule015LinearPowerTimesCubicPowerRewriting with
    id := "integration.rubi01_03_01Rule015UnsplitOppositeCardanoFactors"
    conditions := [.ne (.var "d") (.int 0), .defined (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d"))
        (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))) (.int 2))))) (.pow (.int 3) (.int (-1)))))]
    offCutReal := []
    offCutComplex := []
    result := .var "I1"
    integrals := [("I1", unsplitCardano (cardanoOppositeRoot cardanoSquareRoot))] }

noncomputable def rubi01_03_01Rule015UnsplitOppositeCardanoFactors.heads : List HeadSemantics := []

theorem rubi01_03_01Rule015UnsplitOppositeCardanoFactors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule015UnsplitOppositeCardanoFactors.heads rubi01_03_01Rule015UnsplitOppositeCardanoFactors .real :=
  ⟨by simp [rubi01_03_01Rule015UnsplitOppositeCardanoFactors.heads, AllHeadsHaveMeaning], fun E _ =>
    cardano_unsplit_holds (InterpretationLaws.realWithHeads E) (fun n hn => Nat.cast_pos.2 hn) _
      (isCardanoRoot_opposite (InterpretationLaws.realWithHeads E)
        (isDiscriminantRoot_sqrt (InterpretationLaws.realWithHeads E)))⟩

theorem rubi01_03_01Rule015UnsplitOppositeCardanoFactors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule015UnsplitOppositeCardanoFactors.heads rubi01_03_01Rule015UnsplitOppositeCardanoFactors .complex :=
  ⟨by simp [rubi01_03_01Rule015UnsplitOppositeCardanoFactors.heads, AllHeadsHaveMeaning], fun E _ =>
    cardano_unsplit_holds (InterpretationLaws.complexWithHeads E) (fun n hn => by
      refine ⟨?_, ?_, ?_⟩ <;> simp [hn]) _
      (isCardanoRoot_opposite (InterpretationLaws.complexWithHeads E)
        (isDiscriminantRoot_sqrt (InterpretationLaws.complexWithHeads E)))⟩

end OSR.Rubi
