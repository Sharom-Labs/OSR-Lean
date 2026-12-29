module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
import OSR.Toolkit.LocallyConstantScale

@[expose] public section

/-! Use the combined coefficient `f^m` without imposing relations on the other orders. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev integralScaleSourceMonomial : Expr := .pow (.app2 .mul (.var "f") (.var "x")) (.var "m")
abbrev integralScaleResidualMonomial : Expr := .pow (.var "x") (.var "m")
abbrev integralScaleCoefficient : Expr := .pow (.var "f") (.var "m")
abbrev integralScaleProduct (U A B : Expr) : Expr := .app2 .mul (.app2 .mul U A) B

def combinedScaleCondition : Condition := .or (.int (.var "m")) (.gt (.var "f") (.int 0))

/-- Integral orders separate a signed scale; any remaining order separates a positive scale. -/
private theorem combined_scale (E : HeadInterpretation ℝ) (A B : Expr) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" [combinedScaleCondition] (integralScaleProduct integralScaleSourceMonomial A B)
      (.app2 .mul integralScaleCoefficient (.var "I1")) [("I1", integralScaleProduct integralScaleResidualMonomial A B)] := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.reductionHolds_of_locally_constant_factor [integralScaleSourceMonomial] [integralScaleResidualMonomial] (factorsOfProduct A ++ factorsOfProduct B)
    (factorsOfProduct A ++ factorsOfProduct B) ?_ ?_ (by decide) ?_ ?_
  · simp [integralScaleProduct, factorsOfProduct, List.append_assoc]
  · simp [integralScaleProduct, factorsOfProduct, List.append_assoc]
  · intro env _ t
    generalize factorsOfProduct A ++ factorsOfProduct B = ls
    induction ls with
    | nil => trivial
    | cons a as hs => exact ⟨fun h => ⟨h, rfl⟩, hs⟩
  · intro env hc t h
    let ρ := Function.update env "x" t
    have HR (a : Expr) := termIsDefined_pow_iff_and_exprValue_pow_of_not_closed
      (I := I) (P := P) (ρ := ρ) (a := a) (e := .var "m") (by decide)
    have hS : P.powDefined (env "f" * t) (env "m") :=
      ((HR _).1.mp h.self_of_nhds.1.1).2.2
    have h_split : P.powDefined t (env "m") ∧ P.powDefined (env "f") (env "m") ∧
        P.pow (env "f") (env "m") * P.pow t (env "m") = P.pow (env "f" * t) (env "m") := by
      rcases hc.1 with hi | hp
      · obtain ⟨j, hj⟩ := hi.2
        change env "m" = (j : ℝ) at hj
        have hN := L.pow.ne_zero _ _ hS
        rw [hj]
        exact ⟨L.pow.int_defined t j (right_ne_zero_of_mul hN),
          L.pow.int_defined (env "f") j (left_ne_zero_of_mul hN), by rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, mul_zpow]⟩
      · have hf : 0 < env "f" := by
          simpa [exprValue, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hp.2.2
        rcases hS with hs | ⟨hn, j, hj⟩
        · have ht := pos_of_mul_pos_right hs hf.le
          exact ⟨.inl ht, .inl hf, (Real.mul_rpow hf.le ht.le).symm⟩
        · rw [hj]
          exact ⟨L.pow.int_defined t j (right_ne_zero_of_mul hn),
            L.pow.int_defined (env "f") j hf.ne', by rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, mul_zpow]⟩
    have hconst (v : ℝ) : exprValue I P (Function.update env "x" v) integralScaleCoefficient = P.pow (env "f") (env "m") := by
      rfl
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b hb
      have e := List.mem_singleton.1 hb
      subst b
      exact (HR _).1.mpr ⟨trivial, trivial, h_split.1⟩
    · exact (HR _).1.mpr ⟨trivial, trivial, h_split.2.1⟩
    · exact (hasDerivAt_const t (P.pow (env "f") (env "m"))).congr_of_eventuallyEq
        (.of_forall fun v => hconst v)
    · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hconst]
      change P.pow (env "f") (env "m") * P.pow t (env "m") = P.pow (env "f" * t) (env "m")
      exact h_split.2.2

/-- Write the scale as `f^m` and leave both other factors unchanged. -/
def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale : CalculusRule := { rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:5"
  result := .app2 .mul integralScaleCoefficient (.var "I1")
  integrals := [("I1", integralScaleProduct integralScaleResidualMonomial (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))]
  offCutComplex := []
  conditions := [combinedScaleCondition] }

def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale_holds_real :
    rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale.heads .real :=
  ⟨by simp [rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingWithCombinedScale.heads, AllHeadsHaveMeaning], fun E _ => combined_scale E _ _⟩

/-- Write the scale as `f^m` and leave both other factors unchanged. -/
def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale : CalculusRule := { rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting with
  id := "integration.rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:6"
  result := .app2 .mul integralScaleCoefficient (.var "I1")
  integrals := [("I1", integralScaleProduct integralScaleResidualMonomial (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))]
  offCutComplex := []
  conditions := [combinedScaleCondition] }

def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale_holds_real :
    rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale.heads .real :=
  ⟨by simp [rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingWithCombinedScale.heads, AllHeadsHaveMeaning], fun E _ => combined_scale E _ _⟩

/-- Write the scale as `f^m` and leave both other factors unchanged. -/
def rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale : CalculusRule := { rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:99"
  result := .app2 .mul integralScaleCoefficient (.var "I1")
  integrals := [("I1", integralScaleProduct integralScaleResidualMonomial (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "mn")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))]
  offCutComplex := []
  conditions := [combinedScaleCondition] }

def rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale_holds_real :
    rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.heads .real :=
  ⟨by simp [rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.heads, AllHeadsHaveMeaning], fun E _ => combined_scale E _ _⟩

/-- Write the scale as `f^m` and leave both other factors unchanged. -/
def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale : CalculusRule := { rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting with
  id := "integration.rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:102"
  result := .app2 .mul integralScaleCoefficient (.var "I1")
  integrals := [("I1", integralScaleProduct integralScaleResidualMonomial (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "mn")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "p")))]
  offCutComplex := []
  conditions := [combinedScaleCondition] }

def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale_holds_real :
    rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale.heads .real :=
  ⟨by simp [rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingWithCombinedScale.heads, AllHeadsHaveMeaning], fun E _ => combined_scale E _ _⟩

/-- Write the scale as `f^m` and leave both other factors unchanged. -/
def rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale : CalculusRule := { rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:80"
  result := .app2 .mul integralScaleCoefficient (.var "I1")
  integrals := [("I1", integralScaleProduct integralScaleResidualMonomial (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))]
  offCutComplex := []
  conditions := [combinedScaleCondition] }

def rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.heads : List HeadSemantics := []

theorem rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale_holds_real :
    rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.heads .real :=
  ⟨by simp [rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingWithCombinedScale.heads, AllHeadsHaveMeaning], fun E _ => combined_scale E _ _⟩

end OSR.Rubi
