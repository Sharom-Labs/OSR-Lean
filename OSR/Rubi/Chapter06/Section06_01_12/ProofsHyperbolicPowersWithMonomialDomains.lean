module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules003To066
public import OSR.Toolkit.BasePowers
public import OSR.Toolkit.LocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Scaled monomial factors beside unchanged powers of affine sinh or cosh -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem hyperbolic_monomial_domain {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} {cs : List Condition} {F : Expr} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (S : PowerDefinedOfPositiveScaleLaw I P)
    (hc : hasCondition cs (.or (.or (.nint (.var "n")) (.int (.var "m"))) (.gt (.var "e") (.int 0))) = true)
    (hn : Expr.occurs (.pow (.var "x") (.var "n")) F = true)
    (he : Expr.occurs (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) F = true) :
    MonomialDefined I P cs F "m" := by
  intro env h x hF
  have hchart := h.conditionHolds_of_contains_condition hc
  have hm := L.termIsDefined_of_occurs (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) hF (by simpa [Expr.isArgList] using he)
  simp only [ConditionHolds, TermIsDefined, exprValue, Expr.closed, Function.update_of_ne,
    Function.update_self, String.reduceEq, Bool.false_eq_true, false_and, false_or,
    ne_eq, not_false_eq_true, true_and, Int.cast_zero] at hchart hm
  rcases hchart with (hi | hj) | hpos
  · exact A _ (L.powDefined_x_of_pow_occurs (by decide) hF hn) hi
  · exact S _ _ _ (.inl hj) hm
  · exact S _ _ _ (.inr hpos) hm

/-- Retain the integer split and require a chart for the new power of `x`. -/
def rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain : CalculusRule := { rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting with
  id := "integration.rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:23"
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .or (.or (.nint (.var "n")) (.int (.var "m"))) (.gt (.var "e") (.int 0))] }

noncomputable def rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads : List HeadSemantics := rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads

theorem rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (S : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.conditions rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.body rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.result rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (hyperbolic_monomial_domain L A S (by decide) (by decide) (by decide))

theorem rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads, rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads, rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

theorem rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_instance_real :
    let r := rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" || s = "a" then 1 else if s = "n" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain, rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_instance_complex :
    let r := rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "e" || s = "a" then 1 else if s = "n" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain, rubi06_01_12Rule025XPowerTimesPowerOfLinearInSinhOfBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

/-- Retain the integer split and require a chart for the new power of `x`. -/
def rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain : CalculusRule := { rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting with
  id := "integration.rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:24"
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .or (.or (.nint (.var "n")) (.int (.var "m"))) (.gt (.var "e") (.int 0))] }

noncomputable def rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads : List HeadSemantics := rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads

theorem rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (S : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.conditions rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.body rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.result rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (hyperbolic_monomial_domain L A S (by decide) (by decide) (by decide))

theorem rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads, rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads, rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

theorem rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_instance_real :
    let r := rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" || s = "a" then 1 else if s = "n" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain, rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_instance_complex :
    let r := rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "e" || s = "a" then 1 else if s = "n" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain, rubi06_01_12Rule026XPowerTimesPowerOfLinearInCoshOfBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

/-- Retain the integer split and require a chart for the new power of `x`. -/
def rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain : CalculusRule := { rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting with
  id := "integration.rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:49"
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .or (.or (.nint (.var "n")) (.int (.var "m"))) (.gt (.var "e") (.int 0))] }

noncomputable def rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads : List HeadSemantics := rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads

theorem rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (S : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.conditions rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.body rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.result rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (hyperbolic_monomial_domain L A S (by decide) (by decide) (by decide))

theorem rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads, rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads, rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

theorem rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_instance_real :
    let r := rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" || s = "a" then 1 else if s = "n" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain, rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_instance_complex :
    let r := rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "e" || s = "a" then 1 else if s = "n" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain, rubi06_01_12Rule057XPowerTimesPowerOfLinearInSinhOfBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

/-- Retain the integer split and require a chart for the new power of `x`. -/
def rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain : CalculusRule := { rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting with
  id := "integration.rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:50"
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .or (.or (.nint (.var "n")) (.int (.var "m"))) (.gt (.var "e") (.int 0))] }

noncomputable def rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads : List HeadSemantics := rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads

theorem rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (S : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.conditions rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.body rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.result rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (hyperbolic_monomial_domain L A S (by decide) (by decide) (by decide))

theorem rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads, rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads, rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

theorem rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_instance_real :
    let r := rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" || s = "a" then 1 else if s = "n" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain, rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_instance_complex :
    let r := rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "e" || s = "a" then 1 else if s = "n" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain, rubi06_01_12Rule058XPowerTimesPowerOfLinearInCoshOfBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

/-- Retain the integer split and require a chart for the new power of `x`. -/
def rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain : CalculusRule := { rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting with
  id := "integration.rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:53"
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .or (.or (.nint (.var "n")) (.int (.var "m"))) (.gt (.var "e") (.int 0))] }

noncomputable def rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads : List HeadSemantics := rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads

theorem rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (S : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.conditions rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.body rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.result rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (hyperbolic_monomial_domain L A S (by decide) (by decide) (by decide))

theorem rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads, rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain.heads, rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

theorem rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_instance_real :
    let r := rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" || s = "a" then 1 else if s = "n" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain, rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain_instance_complex :
    let r := rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "e" || s = "a" then 1 else if s = "n" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewritingWithMonomialDomain, rubi06_01_12Rule061XPowerTimesPowerOfLinearInSinhOfBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

/-- Retain the integer split and require a chart for the new power of `x`. -/
def rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain : CalculusRule := { rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting with
  id := "integration.rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain"
  legacyId := some "rubi:6 Hyperbolic functions/6.1 Hyperbolic sine/6.1.12 (e x)^m (a+b sinh(c+d x^n))^p:54"
  conditions := [.int (.fn "k" (.args [(.var "m")])),
    .ne (.var "e") (.int 0),
    .or (.or (.nint (.var "n")) (.int (.var "m"))) (.gt (.var "e") (.int 0))] }

noncomputable def rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads : List HeadSemantics := rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads

theorem rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (A : NonintegerPowerImpliesAllPowers P) (S : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.conditions rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.body rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.result rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.integrals :=
  L.reductionHolds_scaled_monomial_with_integer_part "e" "m" "k" [] (by decide) (by decide) (hyperbolic_monomial_domain L A S (by decide) (by decide) (by decide))

theorem rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads, rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_of_laws (InterpretationLaws.realWithHeads E) (NonintegerPowerImpliesAllPowers.realWithHeads E) PowerDefinedOfPositiveScaleLaw.real⟩

theorem rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain.heads, rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting.heads], fun E _ =>
    rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_holds_of_laws (InterpretationLaws.complexWithHeads E) (NonintegerPowerImpliesAllPowers.complexWithHeads E) PowerDefinedOfPositiveScaleLaw.complex⟩

theorem rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_instance_real :
    let r := rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "e" || s = "a" then 1 else if s = "n" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain, rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain_instance_complex :
    let r := rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "e" || s = "a" then 1 else if s = "n" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewritingWithMonomialDomain, rubi06_01_12Rule062XPowerTimesPowerOfLinearInCoshOfBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

end OSR.Rubi
