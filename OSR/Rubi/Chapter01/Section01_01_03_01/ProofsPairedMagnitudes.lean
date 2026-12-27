module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedLocallyConstantFactor
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Combine equally powered factors on the magnitude of their expanded product -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

namespace MonomialPairedMagnitudes

abbrev y := Expr.pow (v "x") (v "n")
abbrev combined := paired (base "a1" "b1" y) (base "a2" "b2" y) (product "a1" "b1" "a2" "b2" y) (v "p")

end MonomialPairedMagnitudes
open MonomialPairedMagnitudes

/-- Combine the magnitudes and keep each individual phase at the shared exponent. -/
def rubi01_01_03_01Rule052CombinePairedMagnitudes : CalculusRule where
  id := "integration.rubi01_01_03_01Rule052CombinePairedMagnitudes"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:49"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_03_01Rule052TwoBinomialPowersRewriting.body
  result := .var "I1"
  integrals := [("I1", combined)]
  independent := rubi01_01_03_01Rule052TwoBinomialPowersRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b1") (.var "a2")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)]
  priority := rubi01_01_03_01Rule052TwoBinomialPowersRewriting.priority
  description := "RUBI 1.1.3.1 #49: merge the magnitudes of equally powered factors"
  provenance := rubi01_01_03_01Rule052TwoBinomialPowersRewriting.provenance

private theorem rubi01_01_03_01Rule052CombinePairedMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_01_03_01Rule052CombinePairedMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule052CombinePairedMagnitudes, rubi01_01_03_01Rule052TwoBinomialPowersRewriting, combined, y, paired, phase, magnitude, base, product, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨hY, hu⟩, -, hv⟩ := hF
  generalize P.pow x (env "n") = z at *
  have eq : env "a1" * env "a2" + env "b1" * env "b2" * z^2 =
      (env "a1" + env "b1" * z) * (env "a2" + env "b2" * z) := by
    linear_combination -z * hc
  obtain ⟨hu0, hv0, du, dv, dz, ee⟩ := paired_values L S eq hu hv
  refine ⟨⟨⟨⟨⟨hY, ⟨hY, S.absDefined _⟩, hu0⟩, du⟩, ⟨⟨hY, ⟨hY, S.absDefined _⟩, hv0⟩, dv⟩⟩, ⟨⟨hY, S.absDefined _⟩, dz⟩⟩, ?_⟩
  rw [ee]

theorem rubi01_01_03_01Rule052CombinePairedMagnitudes_holds_real : rubi01_01_03_01Rule052CombinePairedMagnitudes.HoldsForAllExponents .real :=
  rubi01_01_03_01Rule052CombinePairedMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "p" then 1/2 else if k = "a1" ∨ k = "a2" ∨ k = "x" then 1 else 0
    AllConditionsHold .real .real env rubi01_01_03_01Rule052CombinePairedMagnitudes.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_01Rule052CombinePairedMagnitudes.body := by
  norm_num [rubi01_01_03_01Rule052CombinePairedMagnitudes, rubi01_01_03_01Rule052TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_01_03_01Rule052CombinePairedMagnitudes_holds_complex : rubi01_01_03_01Rule052CombinePairedMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Rule052CombinePairedMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "p" then 1/2 else if k = "a1" ∨ k = "a2" ∨ k = "x" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_01_03_01Rule052CombinePairedMagnitudes.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_03_01Rule052CombinePairedMagnitudes.body := by
  norm_num [rubi01_01_03_01Rule052CombinePairedMagnitudes, rubi01_01_03_01Rule052TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

end OSR.Rubi
