module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules020To070
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Inverting and absorbing powers without selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Inverting the second power changes the sign of its exponent and preserves its domain. -/
def rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents : CalculusRule := { rubi01_01_03_03Rule020TwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:17"
  conditions := [] }

theorem rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents.conditions rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents.body rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents.result rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents, rubi01_01_03_03Rule020TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d,
      env "q" = q at *
  obtain ⟨⟨hx, hA⟩, -, hB⟩ := hF
  have h := L.alg.mul_int _ _ (-1) hB
  have e : -1 * q = q * ((-1 : ℤ) : 𝕜) := by push_cast; ring
  rw [← e, zpow_neg_one] at h
  refine ⟨⟨⟨hx, hA⟩, ⟨hx, h.1⟩, ?_⟩, ?_⟩
  · rw [h.2]
    exact inv_ne_zero (L.alg.ne_zero _ _ hB)
  · rw [h.2, inv_inv]

theorem rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents_holds_real : rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents.HoldsForAllExponents .real :=
  rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents_holds_complex : rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_03Rule020TwoBinomialPowersRewritingAnyExponents_holds_of_laws InterpretationLaws.complex


/-- An integral outer exponent multiplies exponents. The inner power of x is defined if the new exponent is integral or the input exponent is nonintegral. -/
def rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower : CalculusRule := { rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting with
  id := "integration.rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.3 (a+b x^n)^p (c+d x^n)^q:55"
  conditions := [.int (.var "p"), .ne (.var "p") (.int 0),
    .or (.int (.app2 .mul (.var "m") (.pow (.var "p") (.int (-1))))) (.nint (.var "m"))] }

def rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower.heads : List HeadSemantics := rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting.heads

theorem rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower_holds_of_laws (L : InterpretationLaws I P)
    (domain : ∀ {x m r : 𝕜}, P.powDefined x m →
      ((∃ j : ℤ, r = j) ∨ ¬ ∃ j : ℤ, m = j) → P.powDefined x r) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower.conditions rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower.body rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower.result rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower, rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨k, rfl⟩, hk, hratio⟩ := hc
  obtain ⟨⟨hx, hu, hp⟩, hv, hq⟩ := hF
  have hr := domain hx (hratio.imp And.right id)
  have he : (m * (k : 𝕜)⁻¹) * (k : 𝕜) = m := by field_simp
  have h1 := L.alg.mul_int _ _ k hr
  rw [he] at h1
  have h2 := L.pow.int_defined (P.pow x (m * (k : 𝕜)⁻¹) * I.ext.fn "u" [x]) k
    (mul_ne_zero (L.alg.ne_zero _ _ hr) (L.pow.ne_zero _ _ hp))
  refine ⟨⟨⟨⟨⟨hk, hr⟩, hu⟩, h2⟩, ⟨hv, hq⟩⟩, ?_⟩
  rw [L.pow.pow_int _ k, mul_zpow, ← h1.2, ← L.pow.pow_int]

theorem rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower_holds_real :
    rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower.heads .real := by
  refine ⟨by simp [rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower.heads, rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower_holds_of_laws L fun {x m r} hx hr => ?_
  rcases hr with ⟨j, rfl⟩ | hm
  · exact L.pow.int_defined _ _ (L.pow.ne_zero _ _ hx)
  · exact Or.inl (hx.resolve_right fun h => hm h.2)

theorem rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower_holds_complex :
    rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower.heads, rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  refine rubi01_01_03_03Rule070XPowerTimesTwoFunctionPowersRewritingDefinedInnerPower_holds_of_laws L fun {x m r} hx hr => ?_
  rcases hr with ⟨j, rfl⟩ | hm
  · exact L.pow.int_defined _ _ (L.pow.ne_zero _ _ hx)
  · exact Or.inl (hx.resolve_right fun h => hm h.2)

end OSR.Rubi
