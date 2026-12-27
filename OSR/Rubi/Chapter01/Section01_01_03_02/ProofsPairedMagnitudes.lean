module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedLocallyConstantFactor
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Combine equally powered factors on the magnitude of their expanded product -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer


/-- Keep the individual phases and combine the magnitudes at the shared exponent. -/
def rubi01_01_03_02Rule106CombinePairedMagnitudes : CalculusRule where
  id := "integration.rubi01_01_03_02Rule106CombinePairedMagnitudes"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:82"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_03_02Rule106XPowerTimesTwoBinomialPowersRewriting.body
  result := .var "I1"
  integrals := [("I1", mul (monomial "c" "m") (paired (base "a1" "b1" (.pow (v "x") (v "n"))) (base "a2" "b2" (.pow (v "x") (v "n")))
    (product "a1" "b1" "a2" "b2" (.pow (v "x") (v "n"))) (v "p")))]
  independent := rubi01_01_03_02Rule106XPowerTimesTwoBinomialPowersRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b1") (.var "a2")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)]
  priority := rubi01_01_03_02Rule106XPowerTimesTwoBinomialPowersRewriting.priority
  description := "RUBI 1.1.3.2 #82: merge the magnitudes of equally powered factors"
  provenance := rubi01_01_03_02Rule106XPowerTimesTwoBinomialPowersRewriting.provenance

private theorem rubi01_01_03_02Rule106CombinePairedMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_01_03_02Rule106CombinePairedMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule106CombinePairedMagnitudes, rubi01_01_03_02Rule106XPowerTimesTwoBinomialPowersRewriting, paired, phase, magnitude, base, product, monomial, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨hW, hu⟩, hv⟩ := hF
  generalize P.pow x (env "n") = y at *
  have eq : env "a1" * env "a2" + env "b1" * env "b2" * y^2 =
      (env "a1" + env "b1"*y) * (env "a2" + env "b2"*y) := by
    linear_combination -y*hc
  have hY := hu.1
  obtain ⟨_, hu⟩ := hu
  obtain ⟨_, hv⟩ := hv
  obtain ⟨hu0, hv0, du, dv, dz, ee⟩ := paired_values L S eq hu hv
  refine ⟨⟨hW, ⟨⟨⟨hY, ⟨⟨hY, S.absDefined _⟩, hu0⟩⟩, du⟩, ⟨⟨hY, ⟨⟨hY, S.absDefined _⟩, hv0⟩⟩, dv⟩⟩,
    ⟨⟨hY, S.absDefined _⟩, dz⟩⟩, ?_⟩
  rw [ee]
  ring

theorem rubi01_01_03_02Rule106CombinePairedMagnitudes_holds_real : rubi01_01_03_02Rule106CombinePairedMagnitudes.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule106CombinePairedMagnitudes_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "p" then 1/2 else if k = "b2" then -1 else if k = "x" ∨ k = "f" ∨ k = "e" ∨ k = "c" ∨ k = "a" ∨ k = "g" ∨ k = "b1" then 1 else if k = "a1" ∨ k = "a2" then 2 else 0
    AllConditionsHold .real .real env rubi01_01_03_02Rule106CombinePairedMagnitudes.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule106CombinePairedMagnitudes.body := by
  norm_num [rubi01_01_03_02Rule106CombinePairedMagnitudes, rubi01_01_03_02Rule106XPowerTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

theorem rubi01_01_03_02Rule106CombinePairedMagnitudes_holds_complex : rubi01_01_03_02Rule106CombinePairedMagnitudes.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_02Rule106CombinePairedMagnitudes_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "p" then 1/2 else if k = "b2" then -1 else if k = "x" ∨ k = "f" ∨ k = "e" ∨ k = "c" ∨ k = "a" ∨ k = "g" ∨ k = "b1" then 1 else if k = "a1" ∨ k = "a2" then 2 else 0
    AllConditionsHold .complex .complex env rubi01_01_03_02Rule106CombinePairedMagnitudes.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_03_02Rule106CombinePairedMagnitudes.body := by
  norm_num [rubi01_01_03_02Rule106CombinePairedMagnitudes, rubi01_01_03_02Rule106XPowerTimesTwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers,
    evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

end OSR.Rubi
