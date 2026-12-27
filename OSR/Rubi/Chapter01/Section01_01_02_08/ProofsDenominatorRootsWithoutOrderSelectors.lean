module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules004To104
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Denominator-root substitutions in three-factor products -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower

/-- The denominator needs a rational order, and the affine slope must be nonzero. -/
def rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder : CalculusRule :=
  { rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution with
    id := "integration.rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:113"
    conditions := [.rat (.var "n"), .ne (.var "d") (.int 0)] }

noncomputable def rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads := [OSR.Heads.denominator]

theorem rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.x rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.conditions rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.body rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.result
      rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.integrals rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"c", "d", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_left_swapped (.pow (.variable_of_linear_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _
    (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide)) (.root_pow K r)) (.pow (.quadratic_binomial_of_linear_root_substitution
    K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))

theorem rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads, Heads.denominator], fun E hE => rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads]) _ rfl)⟩

theorem rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads, Heads.denominator], fun E hE => rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads]) _ rfl)⟩

/-- Only the rational order is a parameter condition: a defined source already forces the scale to be nonzero. -/
def rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder : CalculusRule :=
  { rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution with
    id := "integration.rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:166"
    conditions := [.rat (.var "m")] }

noncomputable def rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads := [OSR.Heads.denominator]

private theorem scaled_root_substitution_with_nonzero_scale {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.x [.rat (.var "m"), .ne (.var "e") (.int 0)] rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.body rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.result
      rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.integrals rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))) (.pow
    (.app2 _ (.var rfl) (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1)
    rfl))))) (.var rfl) (by decide))

theorem rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.x rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.conditions rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.body rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.result
      rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.integrals rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.substs := by
  intro env hc t ht
  have hp : P.powDefined (env "e" * t) (env "m") := by
    have h := Filter.Eventually.self_of_nhds ht
    simp [rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder, rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution, DefinedWithPowers, Expr.closed, evalWithPowers] at h
    exact h.1.1
  have he : env "e" ≠ 0 := fun h => (K.ne_zero _ _ hp) (by rw [h, zero_mul])
  apply scaled_root_substitution_with_nonzero_scale K A _L D env _ t ht
  intro c h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact hc _ List.mem_cons_self
  · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using he

theorem rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads, Heads.denominator], fun E hE => rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads]) _ rfl)⟩

theorem rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads, Heads.denominator], fun E hE => rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.heads]) _ rfl)⟩

example :
    let env : String → ℝ := fun key => if key = "c" then 0 else if key = "m" then 0 else 1
    (∀ c ∈ rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.conditions,
      ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.body := by
  norm_num [rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder, rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, Expr.closed, PowerExtension.real]
  exact ⟨1, by norm_num⟩

example :
    let env : String → ℂ := fun key => if key = "c" then 0 else if key = "m" then 0 else 1
    (∀ c ∈ rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.conditions,
      ConditionHoldsWithPowers .complex .complex env c) ∧
    DefinedWithPowers .complex .complex env rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.body := by
  norm_num [rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder, rubi01_01_02_08Rule047XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, Expr.closed, PowerExtension.complex]
  exact ⟨1, by norm_num⟩

example :
    let env : String → ℝ := fun key => if key = "c" then 0 else if key = "m" then 0 else 1
    (∀ c ∈ rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.conditions,
      ConditionHoldsWithPowers .real .real env c) ∧
    DefinedWithPowers .real .real env rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.body := by
  norm_num [rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder, rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, Expr.closed, PowerExtension.real]
  exact ⟨0, by norm_num⟩

example :
    let env : String → ℂ := fun key => if key = "c" then 0 else if key = "m" then 0 else 1
    (∀ c ∈ rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.conditions,
      ConditionHoldsWithPowers .complex .complex env c) ∧
    DefinedWithPowers .complex .complex env rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder.body := by
  norm_num [rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionAtAnyRationalRootOrder, rubi01_01_02_08Rule104XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, Expr.closed, PowerExtension.complex]
  exact ⟨0, by norm_num⟩

end OSR.Rubi
