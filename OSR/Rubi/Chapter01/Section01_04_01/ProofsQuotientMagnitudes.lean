module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Split the magnitude of a quotient without dividing its phases -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

namespace QuotientMagnitudes
abbrev y := Expr.pow (v "x") (v "n")
abbrev numerator := mul (v "e") (base "a" "b" y)
abbrev denominator := base "c" "d" y
abbrev quotient := mul numerator (inv denominator)
abbrev splitMagnitude := mul (.pow (phase quotient) (v "p"))
  (mul (.pow (magnitude numerator) (v "p")) (inv (.pow (magnitude denominator) (v "p"))))

private theorem split_values {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P)
    {num den p : 𝕜} (h0 : den ≠ 0) (h : P.powDefined (num * den⁻¹) p) :
    let q := num * den⁻¹
    let r := I.fn .abs q
    let a := I.fn .abs num
    let b := I.fn .abs den
    r ≠ 0 ∧ P.powDefined (q * r⁻¹) p ∧ P.powDefined a p ∧ P.powDefined b p ∧
    P.pow b p ≠ 0 ∧
    P.pow (q * r⁻¹) p * (P.pow a p * (P.pow b p)⁻¹) = P.pow q p := by
  dsimp only
  have q0 := L.pow.ne_zero _ _ h
  have rp := S.pos q0
  have ap := S.pos (left_ne_zero_of_mul q0)
  have bp := S.pos h0
  obtain ⟨hphase, eq⟩ := S.split h
  have b0 : P.pow (I.fn .abs den) p ≠ 0 := by
    have hcancel := S.addPow (m := p) (p := -p) bp
    rw [add_neg_cancel, ← Int.cast_zero, L.pow.pow_int, zpow_zero] at hcancel
    intro hz
    rw [hz, zero_mul] at hcancel
    exact one_ne_zero hcancel
  have prod : I.fn .abs (num * den⁻¹) * I.fn .abs den = I.fn .abs num := by
    rw [← S.absMul, inv_mul_cancel_right₀ h0]
  refine ⟨L.pow.ne_zero _ _ (S.powPos (p := p) rp), hphase, S.powPos ap, S.powPos bp, b0, ?_⟩
  rw [← prod, S.mulPow rp bp, mul_inv_cancel_right₀ b0, eq]
end QuotientMagnitudes
open QuotientMagnitudes

/-- Split the powers of the magnitudes; the quotient itself supplies the phase. -/
def rubi01_04_01Rule057SplitQuotientMagnitude : CalculusRule :=
  { rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting with
    id := "integration.rubi01_04_01Rule057SplitQuotientMagnitude"
    integrals := [("I1", mul (v "u") splitMagnitude)]
    offCutComplex := []
    conditions := [] }

private theorem quotient_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi01_04_01Rule057SplitQuotientMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env _ t hF => ?_
  simp only [rubi01_04_01Rule057SplitQuotientMagnitude, rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,
    splitMagnitude, phase, magnitude, quotient, numerator, denominator, base, y, inv] at hF ⊢
  read_rule at hF ⊢
  obtain ⟨⟨hY, -, h0⟩, h⟩ := hF
  obtain ⟨hr, hphase, hnum, hden, hden0, val⟩ := split_values L S h0 h
  refine ⟨⟨⟨⟨⟨hY, hY, h0⟩, ⟨⟨hY, hY, h0⟩, S.absDefined _⟩, hr⟩, hphase⟩,
    ⟨⟨hY, S.absDefined _⟩, hnum⟩, ⟨⟨hY, S.absDefined _⟩, hden⟩, hden0⟩, ?_⟩
  rw [val]

theorem rubi01_04_01Rule057SplitQuotientMagnitude_holds_real :
    rubi01_04_01Rule057SplitQuotientMagnitude.HoldsForAllExponents .real :=
  quotient_holds InterpretationLaws.real MagnitudePowerTransfer.real

theorem rubi01_04_01Rule057SplitQuotientMagnitude_holds_complex :
    rubi01_04_01Rule057SplitQuotientMagnitude.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  quotient_holds InterpretationLaws.complex MagnitudePowerTransfer.complex

example :
    let env : String → ℝ := fun k => if k = "p" then 1/2 else
      if k = "e" ∨ k = "c" then -1 else if k = "b" ∨ k = "d" then 0 else 1
    TermIsDefined .real .real env rubi01_04_01Rule057SplitQuotientMagnitude.body ∧
      ¬ AllConditionsHold .real .real env rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.conditions := by
  norm_num [rubi01_04_01Rule057SplitQuotientMagnitude, rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

example :
    let env : String → ℂ := fun k => if k = "p" then 1/2 else
      if k = "e" ∨ k = "c" then -1 else if k = "b" ∨ k = "d" then 0 else 1
    TermIsDefined .complex .complex env rubi01_04_01Rule057SplitQuotientMagnitude.body ∧
      ¬ AllConditionsHold .complex .complex env rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.conditions := by
  norm_num [rubi01_04_01Rule057SplitQuotientMagnitude, rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Real.one_rpow, Complex.one_cpow]

end OSR.Rubi
