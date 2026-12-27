module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules001To020OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules041To066OfTwoPowersOfLinearAndQuadraticPower
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Transfer the combined exponent to the magnitude of a shared-root factor -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

namespace CommonRootMagnitude

abbrev linear := add (v "d") (mul (v "e") (v "x"))
abbrev weight : Expr := .pow (add (v "f") (mul (v "g") (v "x"))) (v "n")
abbrev square (u : Expr) := Expr.pow u (.int 2)
abbrev neg (u : Expr) := mul (.int (-1)) u
abbrev bTerm (binomial : Bool) : Expr := if binomial then .int 0 else v "b"
abbrev quadratic (binomial : Bool) :=
  add (add (v "a") (mul (bTerm binomial) (v "x"))) (mul (v "c") (square (v "x")))
abbrev complement (binomial : Bool) :=
  mul (add (add (mul (bTerm binomial) (v "e")) (neg (mul (v "c") (v "d"))))
    (mul (mul (v "c") (v "e")) (v "x"))) (inv (square (v "e")))
private theorem factor_identity {𝕜 : Type} [Field 𝕜] {a b c d e x : 𝕜}
    (H : c*d^2 - b*d*e + a*e^2 = 0) (he : e ≠ 0) :
    a + b*x + c*x^2 = (d + e*x) * ((b*e + -1 * (c*d) + c*e*x) * (e^2)⁻¹) := by
  field_simp
  linear_combination H

end CommonRootMagnitude
open CommonRootMagnitude

/-- Merge the magnitudes while preserving the phase of each original power. -/
def rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:3"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", mul weight (merged linear (quadratic false) (complement false) (v "m") (v "p")))]
  independent := rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.priority
  description := "RUBI 1.2.1.4 #3: transfer the exponent on the shared-root magnitude"
  provenance := rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting.provenance

private theorem rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude, rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting, merged, linear, weight, phase, magnitude,
    quadratic, complement, square, neg, bTerm] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or, zero_mul, add_zero, zero_add] at ⊢
  obtain ⟨⟨hu, hv⟩, hq⟩ := hF
  obtain ⟨h, he⟩ := hc
  have he2 := pow_ne_zero 2 he
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  let t := (b * e + -1 * (c*d) + c*e*x) * (e^2)⁻¹
  have hfac : a + b*x + c*x^2 = (d+e*x)*t := by
    have eq := factor_identity (a := a) (b := b) (c := c) (d := d) (x := x)
      (by linear_combination h) he
    simpa [t] using eq
  obtain ⟨hu0, hq0, phu, phq, hm, ht, eq⟩ := values L S hfac hu hq
  refine ⟨⟨hv, ⟨⟨⟨S.absDefined _, hu0⟩, phu⟩, ⟨⟨S.absDefined _, hq0⟩, phq⟩⟩,
    ⟨S.absDefined _, hm⟩, ⟨⟨he2, S.absDefined _⟩, ht⟩⟩, ?_⟩
  rw [eq]
  ring

theorem rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude_holds_real : rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "a" ∨ k = "c" ∨ k = "d" ∨ k = "e" ∨ k = "f" then 1
      else if k = "m" ∨ k = "p" then 1/2 else if k = "b" then 2 else 0
    AllConditionsHold .real .real env rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude, rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

theorem rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude_holds_complex : rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "c" ∨ k = "d" ∨ k = "e" ∨ k = "f" then 1
      else if k = "m" ∨ k = "p" then 1/2 else if k = "b" then 2 else 0
    AllConditionsHold .complex .complex env rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule003TransferPowerOnSharedRootMagnitude, rubi01_02_01_04Version4_16Rule003TwoLinearPowersTimesQuadraticPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

/-- Merge the magnitudes while preserving the phase of each original power. -/
def rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:7"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", mul weight (merged (quadratic false) linear (inv (complement false)) (v "p") (v "m")))]
  independent := rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.priority
  description := "RUBI 1.2.1.4 #7: transfer the exponent on the shared-root magnitude"
  provenance := rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting.provenance

private theorem rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude, rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting, merged, linear, weight, phase, magnitude,
    quadratic, complement, square, neg, bTerm] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or, zero_mul, add_zero, zero_add] at ⊢
  obtain ⟨⟨hu, hv⟩, hq⟩ := hF
  obtain ⟨h, he⟩ := hc
  have he2 := pow_ne_zero 2 he
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  let t := (b * e + -1 * (c*d) + c*e*x) * (e^2)⁻¹
  have hfac : a + b*x + c*x^2 = (d+e*x)*t := by
    have eq := factor_identity (a := a) (b := b) (c := c) (d := d) (x := x)
      (by linear_combination h) he
    simpa [t] using eq
  have t0 := right_ne_zero_of_mul (hfac ▸ L.pow.ne_zero _ _ hq)
  have hback : d+e*x = (a+b*x+c*x^2)*t⁻¹ := by rw [hfac]; field_simp
  obtain ⟨hq0, hu0, phq, phu, hm, ht, eq⟩ := values L S hback hq hu
  refine ⟨⟨hv, ⟨⟨⟨S.absDefined _, hq0⟩, phq⟩, ⟨⟨S.absDefined _, hu0⟩, phu⟩⟩,
    ⟨S.absDefined _, hm⟩, ⟨⟨⟨he2, t0⟩, S.absDefined _⟩, ht⟩⟩, ?_⟩
  rw [eq]
  ring

theorem rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude_holds_real : rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "a" ∨ k = "c" ∨ k = "d" ∨ k = "e" ∨ k = "f" then 1
      else if k = "m" ∨ k = "p" then 1/2 else if k = "b" then 2 else 0
    AllConditionsHold .real .real env rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude, rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

theorem rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude_holds_complex : rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "c" ∨ k = "d" ∨ k = "e" ∨ k = "f" then 1
      else if k = "m" ∨ k = "p" then 1/2 else if k = "b" then 2 else 0
    AllConditionsHold .complex .complex env rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule007TransferPowerOnSharedRootMagnitude, rubi01_02_01_04Version4_16Rule007TwoLinearPowersTimesQuadraticPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

/-- Merge the magnitudes while preserving the phase of each original power. -/
def rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:44"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", mul weight (merged linear (quadratic true) (complement true) (v "m") (v "p")))]
  independent := rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.priority
  description := "RUBI 1.2.1.4 #44: transfer the exponent on the shared-root magnitude"
  provenance := rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting.provenance

private theorem rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude, rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting, merged, linear, weight, phase, magnitude,
    quadratic, complement, square, neg, bTerm] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or, zero_mul, add_zero, zero_add] at ⊢
  obtain ⟨⟨hu, hv⟩, hq⟩ := hF
  obtain ⟨h, he⟩ := hc
  have he2 := pow_ne_zero 2 he
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  let t := (-1 * (c*d) + c*e*x) * (e^2)⁻¹
  have hfac : a + c*x^2 = (d+e*x)*t := by
    have eq := factor_identity (a := a) (b := 0) (c := c) (d := d) (x := x)
      (by linear_combination h) he
    simpa [t] using eq
  obtain ⟨hu0, hq0, phu, phq, hm, ht, eq⟩ := values L S hfac hu hq
  refine ⟨⟨hv, ⟨⟨⟨S.absDefined _, hu0⟩, phu⟩, ⟨⟨S.absDefined _, hq0⟩, phq⟩⟩,
    ⟨S.absDefined _, hm⟩, ⟨⟨he2, S.absDefined _⟩, ht⟩⟩, ?_⟩
  rw [eq]
  ring

theorem rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude_holds_real : rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "c" ∨ k = "d" ∨ k = "e" ∨ k = "f" ∨ k = "p" then 1 else 0
    AllConditionsHold .real .real env rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude, rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude_holds_complex : rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "c" ∨ k = "d" ∨ k = "e" ∨ k = "f" ∨ k = "p" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude.body := by
  norm_num [rubi01_02_01_04Version4_16Rule044TransferPowerOnSharedRootMagnitude, rubi01_02_01_04Version4_16Rule044TwoLinearPowersTimesQuadraticBinomialPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨1, by norm_num⟩

end OSR.Rubi
