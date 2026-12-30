module

public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsWeightedPowersAtArbitraryOuterOrder
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WithoutHeads

@[expose] public section

/-! # Irrational inner orders in 1.2.3.4 #91 and #92

The narrower translated statements already require `n ∉ ℚ`.
Thus their displayed `n ≠ 0` guard is redundant. The release also
uses `Not[RationalQ[n]]` and `ILtQ[p+1,0]`. In that selector, once
`a ≠ 0` is imposed, the existing proof for the literal divisors
already supplies the result in both domains.
-/

namespace OSR.Rubi.WeightedReductionsUnderIrrationalOrderSelectors

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev r91 := rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction
abbrev r92 := rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction
abbrev c91 := rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate
abbrev c92 := rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate
abbrev w91 := rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors
abbrev w92 := rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors

abbrev v := Expr.var
abbrev z := Expr.int
abbrev m := Expr.app2 .mul
abbrev s := Expr.app2 .add
abbrev ord := s (v "p") (z 1)
abbrev twice := Condition.eq (v "n2") (m (z 2) (v "n"))
abbrev discr := Condition.ne (s (.pow (v "b") (z 2)) (m (m (m (z (-1)) (z 4)) (v "a")) (v "c"))) (z 0)
abbrev irr := Condition.nrat (v "n")
abbrev intercept := Condition.ne (v "a") (z 0)
abbrev orderNZ := Condition.ne (v "n") (z 0)

def original (tri : Bool) : CalculusRule := if tri then r91 else r92

def asPrinted (tri : Bool) : CalculusRule := {original tri with
  id := (original tri).id ++ "AsPrinted",
  conditions := [twice] ++ (if tri then [discr] else []) ++ [irr, .int ord, .gt (z 0) ord] }

def printedWithNonzeroIntercept (tri : Bool) : CalculusRule := {asPrinted tri with
  id := (original tri).id ++ "UnderWrittenSelectorWithNonzeroIntercept",
  conditions := (asPrinted tri).conditions ++ [intercept] }

variable {K : Type} [NontriviallyNormedField K] [CharZero K] {I : FieldInterpretation K} {F : PowerExtension I}

omit [CharZero K] in
private theorem order_ne_of_nonrational (env : String → K)
    (h : ConditionHoldsWithPowers I F env irr) : ConditionHoldsWithPowers I F env orderNZ := by
  have hn : env "n" ≠ 0 := fun hz => h.2 ⟨0, by simpa [evalWithPowers] using hz⟩
  simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hn

private theorem original_of_laws (L : InterpretationLaws I F) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (tri : Bool) : (original tri).HoldsForIntegrandWithPowers I F (original tri).body := by
  cases tri
  · change ReductionHoldsForAllExponents I F "x" r92.conditions r92.body r92.result r92.integrals
    intro env hc
    apply rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws L O env
    intro c hm
    change c ∈ r92.conditions ++ [orderNZ] at hm
    rcases List.mem_append.1 hm with hc' | hc'
    · exact hc c hc'
    · obtain rfl := List.mem_singleton.1 hc'
      exact order_ne_of_nonrational env (hc irr (by simp [r92, irr, rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction]))
  · change ReductionHoldsForAllExponents I F "x" r91.conditions r91.body r91.result r91.integrals
    intro env hc
    apply rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_of_laws L O env
    intro c hm
    change c ∈ r91.conditions ++ [orderNZ] at hm
    rcases List.mem_append.1 hm with hc' | hc'
    · exact hc c hc'
    · obtain rfl := List.mem_singleton.1 hc'
      exact order_ne_of_nonrational env (hc irr (by simp [r91, irr, rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction]))

theorem original_holds_real (tri : Bool) : (original tri).HoldsForAllExponents .real := by
  have h := original_of_laws InterpretationLaws.real .real tri
  cases tri <;> exact h

theorem original_holds_complex (tri : Bool) : (original tri).HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by cases tri <;> decide)
  have h := original_of_laws InterpretationLaws.complex .complex tri
  cases tri <;> exact h

private theorem order_nonzero_consequence (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) {env : String → K}
    (h : ConditionHolds I F env (.gt (z 0) ord)) : ConditionHolds I F env (.ne ord (z 0)) := by
  refine ⟨h.2.1, h.1, fun hz => ?_⟩
  exact O.combination _ _ _ _ 1 0 0 (by decide) h.2.2 h.2.2 (by simp [hz])

private theorem release_implies (L : InterpretationLaws I F) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (tri : Bool) (env : String → K)
    (h : ∀ c ∈ (printedWithNonzeroIntercept tri).conditions, ConditionHoldsWithPowers I F env c) :
    ∀ c ∈ (if tri then w91 else w92).conditions, ConditionHoldsWithPowers I F env c := by
  have hn := order_ne_of_nonrational env (h irr (by cases tri <;> simp [printedWithNonzeroIntercept, asPrinted]))
  have hp := (L.conditionHoldsWithPowers_iff_conditionHolds env _).2 (order_nonzero_consequence O
    ((L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (h (.gt (z 0) ord) (by
      cases tri <;> simp [printedWithNonzeroIntercept, asPrinted]))))
  intro c hc
  cases tri
  · change c ∈ [twice, intercept, orderNZ, .ne ord (z 0)] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact h twice (by simp [printedWithNonzeroIntercept, asPrinted])
    · exact h intercept (by simp [printedWithNonzeroIntercept])
    · exact hn
    · exact hp
  · change c ∈ [twice, discr, intercept, orderNZ, .ne ord (z 0)] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · exact h twice (by simp [printedWithNonzeroIntercept, asPrinted])
    · exact h discr (by simp [printedWithNonzeroIntercept, asPrinted])
    · exact h intercept (by simp [printedWithNonzeroIntercept])
    · exact hn
    · exact hp

theorem printed_with_nonzero_intercept_holds_real (tri : Bool) :
    (printedWithNonzeroIntercept tri).HoldsForAllExponents .real := by
  cases tri
  · intro env hc
    exact rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_real
      env (release_implies InterpretationLaws.real .real false env hc)
  · intro env hc
    exact rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_real
      env (release_implies InterpretationLaws.real .real true env hc)

private theorem printed_complex_conditions (tri : Bool) (env : String → ℂ)
    (hc : ∀ c ∈ (printedWithNonzeroIntercept tri).conditions,
      ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex env c) :
    ∀ c ∈ (if tri then w91 else w92).conditions,
      ConditionHoldsWithPrincipalValues FieldInterpretation.complex PowerExtension.complex .complex env c := by
  have hS : ∀ c ∈ (printedWithNonzeroIntercept tri).conditions, c.hasNoConstantBases = true := by
    cases tri <;> exact List.all_eq_true.1 (by decide)
  have hT : ∀ c ∈ (if tri then w91 else w92).conditions, c.hasNoConstantBases = true := by
    cases tri <;> exact List.all_eq_true.1 (by decide)
  let V := PrincipalValueLaws.complex
  intro c hm
  exact conditionHoldsWithPrincipalValues_of_conditionHoldsWithPowers V (hT c hm)
    (release_implies InterpretationLaws.complex .complex tri env
      (fun q hq => conditionHoldsWithPowers_of_conditionHoldsWithPrincipalValues V (hS q hq) (hc q hq)) c hm)

theorem printed_with_nonzero_intercept_holds_complex (tri : Bool) :
    (printedWithNonzeroIntercept tri).HoldsForAllExponents .complex := by
  cases tri
  · intro env hc
    exact rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_complex
      env (printed_complex_conditions false env hc)
  · intro env hc
    exact rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_complex
      env (printed_complex_conditions true env hc)

end OSR.Rubi.WeightedReductionsUnderIrrationalOrderSelectors

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower WeightedReductionsUnderIrrationalOrderSelectors

theorem rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction_holds_real :
    rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) (original_holds_real true)

theorem rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction_holds_complex :
    rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction.heads .complex :=
  .of_off_all_cuts (by decide) <| holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) <|
    holdsOffAllCuts_of_holdsForAllExponents (by decide) (original_holds_complex true)

theorem rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction_holds_real :
    rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) (original_holds_real false)

theorem rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction_holds_complex :
    rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction.heads .complex :=
  .of_off_all_cuts (by decide) <| holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) <|
    holdsOffAllCuts_of_holdsForAllExponents (by decide) (original_holds_complex false)

def rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept : CalculusRule :=
  {printedWithNonzeroIntercept true with
    conditions := (printedWithNonzeroIntercept true).conditions
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:91" }

def rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept.heads : List OSR.HeadSemantics := []

theorem rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept_holds_real :
    rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) (printed_with_nonzero_intercept_holds_real true)

theorem rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept_holds_complex :
    rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept.heads .complex :=
  .of_off_all_cuts (by decide) <| holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) <|
    holdsOffAllCuts_of_holdsForAllExponents (by decide) (printed_with_nonzero_intercept_holds_complex true)

def rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept : CalculusRule :=
  {printedWithNonzeroIntercept false with
    conditions := (printedWithNonzeroIntercept false).conditions
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:92" }

def rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept.heads : List OSR.HeadSemantics := []

theorem rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept_holds_real :
    rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept.heads .real :=
  holdsOffAllCutsWithHeads_real_of_holds_f (by decide) (printed_with_nonzero_intercept_holds_real false)

theorem rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept_holds_complex :
    rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionUnderWrittenSelectorWithNonzeroIntercept.heads .complex :=
  .of_off_all_cuts (by decide) <| holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) <|
    holdsOffAllCuts_of_holdsForAllExponents (by decide) (printed_with_nonzero_intercept_holds_complex false)

end OSR.Rubi
