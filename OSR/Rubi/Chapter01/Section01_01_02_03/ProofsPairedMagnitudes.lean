module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Combine equally powered factors on the magnitude of their expanded product -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

namespace QuadraticPairedMagnitudes

abbrev y := sqExpr (v "x")
abbrev combined := paired (base "a" "b" y) (base "c" "d" y) (product "a" "b" "c" "d" y) (v "p")

end QuadraticPairedMagnitudes
open QuadraticPairedMagnitudes

/-- Combine the magnitudes and keep each individual phase at the shared exponent. -/
def rubi01_01_02_03Rule010CombinePairedMagnitudes : CalculusRule where
  id := "integration.rubi01_01_02_03Rule010CombinePairedMagnitudes"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q:27"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.body
  result := .var "I1"
  integrals := [("I1", combined)]
  independent := rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)]
  priority := rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.priority
  description := "RUBI 1.1.2.3 #27: merge the magnitudes of equally powered factors"
  provenance := rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting.provenance

private theorem rubi01_01_02_03Rule010CombinePairedMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_01_02_03Rule010CombinePairedMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule010CombinePairedMagnitudes, rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting, combined, y, paired, phase, magnitude, base, product, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hu, hv⟩ := hF
  generalize x ^ 2 = z at *
  have eq : env "a" * env "c" + env "b" * env "d" * z^2 =
      (env "a" + env "b" * z) * (env "c" + env "d" * z) := by
    linear_combination -z * hc
  obtain ⟨hu0, hv0, du, dv, dz, ee⟩ := paired_values L S eq hu hv
  refine ⟨⟨⟨⟨⟨S.absDefined _, hu0⟩, du⟩, ⟨⟨S.absDefined _, hv0⟩, dv⟩⟩, ⟨S.absDefined _, dz⟩⟩, ?_⟩
  rw [ee]

theorem rubi01_01_02_03Rule010CombinePairedMagnitudes_holds_real : rubi01_01_02_03Rule010CombinePairedMagnitudes.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule010CombinePairedMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "p" then 1/2 else if k = "a" ∨ k = "c" ∨ k = "x" then 1 else 0
    AllConditionsHold .real .real env rubi01_01_02_03Rule010CombinePairedMagnitudes.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_03Rule010CombinePairedMagnitudes.body := by
  norm_num [rubi01_01_02_03Rule010CombinePairedMagnitudes, rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_01_02_03Rule010CombinePairedMagnitudes_holds_complex : rubi01_01_02_03Rule010CombinePairedMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_03Rule010CombinePairedMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "p" then 1/2 else if k = "a" ∨ k = "c" ∨ k = "x" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_01_02_03Rule010CombinePairedMagnitudes.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_03Rule010CombinePairedMagnitudes.body := by
  norm_num [rubi01_01_02_03Rule010CombinePairedMagnitudes, rubi01_01_02_03Rule010TwoQuadraticBinomialPowersRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

end OSR.Rubi
