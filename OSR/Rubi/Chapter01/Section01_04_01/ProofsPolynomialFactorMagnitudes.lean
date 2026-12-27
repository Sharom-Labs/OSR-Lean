module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules022To061
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Transfer powers across a polynomial quotient while keeping their phases -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

private theorem real_laws (E : HeadInterpretation ℝ) :
    Laws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) where
  absDefined := MagnitudePowerTransfer.real.absDefined
  absMul := MagnitudePowerTransfer.real.absMul
  pos := MagnitudePowerTransfer.real.pos
  powPos := MagnitudePowerTransfer.real.powPos
  split := MagnitudePowerTransfer.real.split
  mulPow := MagnitudePowerTransfer.real.mulPow
  addPow := MagnitudePowerTransfer.real.addPow

private theorem complex_laws (E : HeadInterpretation ℂ) :
    Laws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) where
  absDefined := MagnitudePowerTransfer.complex.absDefined
  absMul := MagnitudePowerTransfer.complex.absMul
  pos := MagnitudePowerTransfer.complex.pos
  powPos := MagnitudePowerTransfer.complex.powPos
  split := MagnitudePowerTransfer.complex.split
  mulPow := MagnitudePowerTransfer.complex.mulPow
  addPow := MagnitudePowerTransfer.complex.addPow

namespace PolynomialFactorMagnitudes
abbrev u := Expr.fn "u" (.args [v "x"])
abbrev dividend := Expr.fn "Px" (.args [v "x"])
abbrev divisor := Expr.fn "Qx" (.args [v "x"])
abbrev quotient := Expr.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [dividend, divisor]) (.args [v "x"])
end PolynomialFactorMagnitudes
open PolynomialFactorMagnitudes

/-- The constant terms and exponents need no sign or order restrictions in this factorization. -/
def rubi01_04_01Rule023TransferPolynomialPowerMagnitude : CalculusRule :=
  { rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting with
    id := "integration.rubi01_04_01Rule023TransferPolynomialPowerMagnitude"
    integrals := [("I1", mul u (merged divisor dividend quotient (v "q") (v "p")))]
    conditions := rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.conditions.take 3 }

noncomputable def rubi01_04_01Rule023TransferPolynomialPowerMagnitude.heads : List HeadSemantics := rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads

private theorem rubi01_04_01Rule023TransferPolynomialPowerMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule023TransferPolynomialPowerMagnitude.conditions rubi01_04_01Rule023TransferPolynomialPowerMagnitude.body rubi01_04_01Rule023TransferPolynomialPowerMagnitude.result rubi01_04_01Rule023TransferPolynomialPowerMagnitude.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc t hF => ?_
  simp only [rubi01_04_01Rule023TransferPolynomialPowerMagnitude, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting, List.take_succ_cons, List.take_zero,
    u, dividend, divisor, quotient, merged, phase, magnitude, inv] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨s1, h1⟩, ⟨s2, h0⟩, ⟨-, h2⟩⟩ := hc
  obtain ⟨⟨hu, hPx, hp⟩, hQx, hq⟩ := hF
  have h3 := L.pow.ne_zero _ _ hq
  have r := poly_quotient_mul hP hQ hR hI
    (g := ⟨fun w => I.ext.fn "Qx" [w], fun w => I.ext.fnDefined "Qx" [w]⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ((hP _ _).1 h0) ⟨t, h3⟩ t
  dsimp only [Heads.polynomialQuotient] at r
  obtain ⟨ha, hb, hpa, hpb, hpc, hpd, val⟩ := values L S (r.2.symm.trans (mul_comm _ _)) hq hp
  refine ⟨?_, ?_⟩
  · exact ⟨hu, ⟨⟨⟨⟨hQx, ⟨hQx, S.absDefined _⟩, ha⟩, hpa⟩,
        ⟨⟨hPx, ⟨hPx, S.absDefined _⟩, hb⟩, hpb⟩⟩,
      ⟨⟨hQx, S.absDefined _⟩, Or.inr hpc⟩, ⟨⟨⟨s1, s2⟩, r.1⟩, S.absDefined _⟩, hpd⟩⟩
  · rw [val]; ring

theorem rubi01_04_01Rule023TransferPolynomialPowerMagnitude_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule023TransferPolynomialPowerMagnitude.heads rubi01_04_01Rule023TransferPolynomialPowerMagnitude .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule023TransferPolynomialPowerMagnitude.heads, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_04_01Rule023TransferPolynomialPowerMagnitude_holds_of_laws (InterpretationLaws.realWithHeads E) (real_laws E) (hE Heads.isPolynomial (by simp [rubi01_04_01Rule023TransferPolynomialPowerMagnitude.heads, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_04_01Rule023TransferPolynomialPowerMagnitude.heads, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_04_01Rule023TransferPolynomialPowerMagnitude.heads, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_04_01Rule023TransferPolynomialPowerMagnitude.heads, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl)⟩

theorem rubi01_04_01Rule023TransferPolynomialPowerMagnitude_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule023TransferPolynomialPowerMagnitude.heads rubi01_04_01Rule023TransferPolynomialPowerMagnitude .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule023TransferPolynomialPowerMagnitude.heads, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_04_01Rule023TransferPolynomialPowerMagnitude_holds_of_laws (InterpretationLaws.complexWithHeads E) (complex_laws E) (hE Heads.isPolynomial (by simp [rubi01_04_01Rule023TransferPolynomialPowerMagnitude.heads, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_04_01Rule023TransferPolynomialPowerMagnitude.heads, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_04_01Rule023TransferPolynomialPowerMagnitude.heads, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_04_01Rule023TransferPolynomialPowerMagnitude.heads, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl)⟩

end OSR.Rubi
