module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Combine equally powered factors on the magnitude of their expanded product -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer


/-- Keep the individual phases and combine the magnitudes at the shared exponent. -/
def rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:53"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", mul (.pow (add (base "a" "b" (v "x")) (mul (v "c") (sqExpr (v "x")))) (v "p")) (paired (base "d" "e" (v "x")) (base "f" "g" (v "x"))
    (product "d" "e" "f" "g" (v "x")) (v "m")))]
  independent := rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.independent
  conditions := [.eq (.var "m") (.var "n"),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0)]
  priority := rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.priority
  description := "RUBI 1.2.1.4 #53: merge the magnitudes of equally powered factors"
  provenance := rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting.provenance

private theorem rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes, rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting, paired, phase, magnitude, base, product, monomial, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨hu, hv⟩, hW⟩ := hF
  obtain ⟨he, hc⟩ := hc
  rw [← he] at hv ⊢
  have eq : env "d" * env "f" + env "e" * env "g" * x^2 =
      (env "d" + env "e"*x) * (env "f" + env "g"*x) := by
    linear_combination -x*hc
  obtain ⟨hu0, hv0, du, dv, dz, ee⟩ := paired_values L S eq hu hv
  refine ⟨⟨hW, ⟨⟨⟨S.absDefined _, hu0⟩, du⟩, ⟨⟨S.absDefined _, hv0⟩, dv⟩⟩,
    ⟨S.absDefined _, dz⟩⟩, ?_⟩
  rw [ee]
  ring

theorem rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes_holds_real : rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "g" then -1 else if k = "x" ∨ k = "e" ∨ k = "c" ∨ k = "a" then 1 else if k = "f" ∨ k = "d" then 2 else 0
    AllConditionsHold .real .real env rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes.body := by
  norm_num [rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes, rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes_holds_complex : rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "g" then -1 else if k = "x" ∨ k = "e" ∨ k = "c" ∨ k = "a" then 1 else if k = "f" ∨ k = "d" then 2 else 0
    AllConditionsHold .complex .complex env rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes.body := by
  norm_num [rubi01_02_01_04Version4_16Rule053CombinePairedMagnitudes, rubi01_02_01_04Version4_16Rule053TwoLinearPowersTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

/-- Keep the individual phases and combine the magnitudes at the shared exponent. -/
def rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:54"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", mul (.pow (base "a" "c" (sqExpr (v "x"))) (v "p")) (paired (base "d" "e" (v "x")) (base "f" "g" (v "x"))
    (product "d" "e" "f" "g" (v "x")) (v "m")))]
  independent := rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.independent
  conditions := [.eq (.var "m") (.var "n"),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0)]
  priority := rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.priority
  description := "RUBI 1.2.1.4 #54: merge the magnitudes of equally powered factors"
  provenance := rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting.provenance

private theorem rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes, rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting, paired, phase, magnitude, base, product, monomial, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨hu, hv⟩, hW⟩ := hF
  obtain ⟨he, hc⟩ := hc
  rw [← he] at hv ⊢
  have eq : env "d" * env "f" + env "e" * env "g" * x^2 =
      (env "d" + env "e"*x) * (env "f" + env "g"*x) := by
    linear_combination -x*hc
  obtain ⟨hu0, hv0, du, dv, dz, ee⟩ := paired_values L S eq hu hv
  refine ⟨⟨hW, ⟨⟨⟨S.absDefined _, hu0⟩, du⟩, ⟨⟨S.absDefined _, hv0⟩, dv⟩⟩,
    ⟨S.absDefined _, dz⟩⟩, ?_⟩
  rw [ee]
  ring

theorem rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes_holds_real : rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "g" then -1 else if k = "x" ∨ k = "e" ∨ k = "c" ∨ k = "a" then 1 else if k = "f" ∨ k = "d" then 2 else 0
    AllConditionsHold .real .real env rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes.body := by
  norm_num [rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes, rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes_holds_complex : rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "g" then -1 else if k = "x" ∨ k = "e" ∨ k = "c" ∨ k = "a" then 1 else if k = "f" ∨ k = "d" then 2 else 0
    AllConditionsHold .complex .complex env rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes.body := by
  norm_num [rubi01_02_01_04Version4_16Rule054CombinePairedMagnitudes, rubi01_02_01_04Version4_16Rule054TwoLinearPowersTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

/-- Keep the individual phases and combine the magnitudes at the shared exponent. -/
def rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:67"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", mul (monomial "g" "n") (paired (base "d" "e" (v "x")) (add (base "a" "b" (v "x")) (mul (v "c") (sqExpr (v "x"))))
    (add (mul (v "d") (v "a")) (mul (mul (v "e") (v "c")) (.pow (v "x") (.int 3)))) (v "p")))]
  independent := rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.independent
  conditions := [.eq (.var "m") (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "b")) (.app2 .mul (.var "e") (.var "a"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "c")) (.app2 .mul (.var "e") (.var "b"))) (.int 0)]
  priority := rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.priority
  description := "RUBI 1.2.1.4 #67: merge the magnitudes of equally powered factors"
  provenance := rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting.provenance

private theorem rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes, rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting, paired, phase, magnitude, base, product, monomial, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨hW, hu⟩, hv⟩ := hF
  obtain ⟨he, h1, h2⟩ := hc
  rw [he] at hu ⊢
  have eq : env "d" * env "a" + env "e" * env "c" * x^3 =
      (env "d" + env "e"*x) * (env "a" + env "b"*x + env "c"*x^2) := by
    linear_combination -x*h1 - x^2*h2
  obtain ⟨hu0, hv0, du, dv, dz, ee⟩ := paired_values L S eq hu hv
  refine ⟨⟨hW, ⟨⟨⟨S.absDefined _, hu0⟩, du⟩, ⟨⟨S.absDefined _, hv0⟩, dv⟩⟩,
    ⟨S.absDefined _, dz⟩⟩, ?_⟩
  rw [ee]
  ring

theorem rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes_holds_real : rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "p" ∨ k = "m" then 1/2 else if k = "b" then -2 else if k = "x" ∨ k = "f" ∨ k = "e" ∨ k = "g" ∨ k = "d" then 1 else if k = "c" ∨ k = "a" then 2 else 0
    AllConditionsHold .real .real env rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes.body := by
  norm_num [rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes, rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes_holds_complex : rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "p" ∨ k = "m" then 1/2 else if k = "b" then -2 else if k = "x" ∨ k = "f" ∨ k = "e" ∨ k = "g" ∨ k = "d" then 1 else if k = "c" ∨ k = "a" then 2 else 0
    AllConditionsHold .complex .complex env rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes.body := by
  norm_num [rubi01_02_01_04Version4_16Rule067CombinePairedMagnitudes, rubi01_02_01_04Version4_16Rule067XPowerTimesLinearPowerTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

end OSR.Rubi
