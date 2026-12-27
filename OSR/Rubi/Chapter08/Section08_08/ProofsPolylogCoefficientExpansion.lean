module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_08.StatedRules002To026
public import OSR.Toolkit.PolyLog
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # The coefficient-extraction expansion of a polylogarithm integral -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- Separate the nonzero coefficient of the written monomial; no relation between the two scales is needed. -/
def rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient : CalculusRule := { rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion with
  id := "integration.rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient"
  conditions := [.ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.app2 .add (.app2 .mul (.int (-1)) (.var "m")) (.app2 .mul (.int (-1)) (.int 1)))])) (.int 0)] }

noncomputable def rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient.heads : List HeadSemantics := [Heads.polynomialCoefficient, Heads.polyLog]

theorem rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis)
    (hcCoeff : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient.conditions rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient.body rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient.result rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient.integrals := by
  intro env hcs t hF
  simp [rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient, rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansion, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, assignmentWithIntegralValues, pl.head,
    pl.dom, K.pow_neg_one, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers,
    I.toInt?_eq] at hcs hF ⊢
  generalize env "c" = c, env "e" = e, env "g" = g, env "h" = h, env "m" = m at *
  obtain ⟨⟨hP, hC⟩, _⟩ := hcs
  simp only [HeadInterpretation.GivesMeaning, Heads.polynomialCoefficient, Heads.polynomialCoefficientMeaning] at hcCoeff
  obtain ⟨_, j, hj⟩ := (hcCoeff.2 _ _).1 hC
  let k : ℤ := -(j : ℤ) - 1
  have hk : m = (k : 𝕜) := by
    dsimp [k]
    push_cast
    linear_combination hj
  subst m
  obtain ⟨⟨⟨hm, hPx⟩, hl⟩, hD⟩ := hF
  have hx : ∀ᶠ x in 𝓝 t, x ≠ 0 := hm.mono fun x h => K.ne_zero _ _ h
  have h1 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∨ P.powDefined x (-1) := hx.mono fun _ => .inl
  have h2 : ∀ᶠ x in 𝓝 t, P.powDefined x (-(k : 𝕜) + -1) := hx.mono fun x h => by
    simpa using K.int_defined x (-k + -1) h
  refine ⟨by from_hyps, fun Φ H1 H2 => ⟨by from_hyps, ?_⟩⟩
  refine ((H1.const_mul _).fun_add H2).congr_deriv ?_
  have ht := hx.self_of_nhds
  have e1 : P.pow t (k : 𝕜) * P.pow t (-(k : 𝕜) + -1) = t⁻¹ := by
    rw [show (-(k : 𝕜) + -1) = ((-k + -1 : ℤ) : 𝕜) by push_cast; ring, K.pow_int, K.pow_int,
      ← zpow_add₀ ht, show k + (-k + -1) = -1 by ring, zpow_neg_one]
  linear_combination -(I.ext.bind ⟨"rubi1", "Coeff"⟩ [fun v => I.ext.fn "Px" [v]] [-(k : 𝕜) + -1] *
    (g + h * I.ln (1 + e * t)) * Lis 2 (c * t)) * e1

theorem rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient.heads rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient.heads, Heads.polyLog, Heads.polynomialCoefficient],
    fun E hE => rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient.heads])))
      (hE Heads.polynomialCoefficient (by simp [rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient.heads]) _ rfl)⟩

theorem rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient.heads rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient.heads, Heads.polyLog, Heads.polynomialCoefficient],
    fun E hE => rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (PolyLogDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient.heads])))
      (hE Heads.polynomialCoefficient (by simp [rubi08_08Rule022XPowerTimesPolynomialTimesLinearInLogOfLinearTimesPolylogExpansionWithNonzeroCoefficient.heads]) _ rfl)⟩

end OSR.Rubi
