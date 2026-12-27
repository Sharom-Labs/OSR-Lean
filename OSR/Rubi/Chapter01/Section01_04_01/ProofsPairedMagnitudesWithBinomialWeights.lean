module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedLocallyConstantFactor
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Combine equally powered factors on the magnitude of their expanded product -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

namespace BinomialWeightedPairedMagnitudes

abbrev y := Expr.pow (v "x") (v "n2")
abbrev combined := paired (base "e1" "f1" y) (base "e2" "f2" y) (product "e1" "f1" "e2" "f2" y) (v "r")
abbrev weight := mul (.pow (base "a" "b" (.pow (v "x") (v "n"))) (v "p"))
  (.pow (base "c" "d" (.pow (v "x") (v "n"))) (v "q"))

end BinomialWeightedPairedMagnitudes
open BinomialWeightedPairedMagnitudes

/-- Combine the magnitudes and keep each individual phase at the shared exponent. -/
def rubi01_04_01Rule047CombinePairedMagnitudes : CalculusRule where
  id := "integration.rubi01_04_01Rule047CombinePairedMagnitudes"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.5 (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:45"
  shape := .antiderivRec; x := "x"
  body := rubi01_04_01Rule047FourBinomialPowersRewriting.body
  result := .var "I1"
  integrals := [("I1", mul weight combined)]
  independent := rubi01_04_01Rule047FourBinomialPowersRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "f1") (.var "e2")) (.app2 .mul (.var "e1") (.var "f2"))) (.int 0)]
  priority := rubi01_04_01Rule047FourBinomialPowersRewriting.priority
  description := "RUBI 1.4.1 #45: merge the magnitudes of equally powered factors"
  provenance := rubi01_04_01Rule047FourBinomialPowersRewriting.provenance

private theorem rubi01_04_01Rule047CombinePairedMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_04_01Rule047CombinePairedMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule047CombinePairedMagnitudes, rubi01_04_01Rule047FourBinomialPowersRewriting, combined, y, weight, paired, phase, magnitude, base, product, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨hW, hY, hu⟩, -, hv⟩ := hF
  generalize P.pow x (env "n2") = z at *
  have eq : env "e1" * env "e2" + env "f1" * env "f2" * z^2 =
      (env "e1" + env "f1" * z) * (env "e2" + env "f2" * z) := by
    linear_combination -z * hc
  obtain ⟨hu0, hv0, du, dv, dz, ee⟩ := paired_values L S eq hu hv
  refine ⟨⟨hW, ⟨⟨⟨⟨hY, ⟨hY, S.absDefined _⟩, hu0⟩, du⟩, ⟨⟨hY, ⟨hY, S.absDefined _⟩, hv0⟩, dv⟩⟩, ⟨⟨hY, S.absDefined _⟩, dz⟩⟩⟩, ?_⟩
  rw [ee]
  ring

theorem rubi01_04_01Rule047CombinePairedMagnitudes_holds_real : rubi01_04_01Rule047CombinePairedMagnitudes.HoldsForAllExponents .real :=
  rubi01_04_01Rule047CombinePairedMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "r" then 1/2 else if k = "n2" then 1 else if k = "e1" ∨ k = "e2" ∨ k = "a" ∨ k = "c" ∨ k = "x" then 1 else 0
    AllConditionsHold .real .real env rubi01_04_01Rule047CombinePairedMagnitudes.conditions ∧
      TermIsDefined .real .real env rubi01_04_01Rule047CombinePairedMagnitudes.body := by
  norm_num [rubi01_04_01Rule047CombinePairedMagnitudes, rubi01_04_01Rule047FourBinomialPowersRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_04_01Rule047CombinePairedMagnitudes_holds_complex : rubi01_04_01Rule047CombinePairedMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_01Rule047CombinePairedMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "r" then 1/2 else if k = "n2" then 1 else if k = "e1" ∨ k = "e2" ∨ k = "a" ∨ k = "c" ∨ k = "x" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_04_01Rule047CombinePairedMagnitudes.conditions ∧
      TermIsDefined .complex .complex env rubi01_04_01Rule047CombinePairedMagnitudes.body := by
  norm_num [rubi01_04_01Rule047CombinePairedMagnitudes, rubi01_04_01Rule047FourBinomialPowersRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

end OSR.Rubi
