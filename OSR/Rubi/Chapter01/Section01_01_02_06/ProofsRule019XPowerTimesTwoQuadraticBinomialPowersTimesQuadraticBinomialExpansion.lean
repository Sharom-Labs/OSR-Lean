module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_06.StatedRules001To020
public import OSR.Toolkit.BasePowers
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.6: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 1.1.2.6 #19 with a positive `g` or an integer `m`. -/
def rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase : CalculusRule := {rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion with
  id := rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion.id ++ "IntegerOrPositiveCase"
  conditions := [.or (.int (.var "m")) (.gt (.var "g") (.int 0))]}

theorem rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase_holds_of_laws (L : InterpretationLaws I P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase.conditions
        rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase.body rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase.result
        rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase.integrals := by
  refine reductionHoldsForAllExponents_of_two_locally_constant_weights (by decide) (by decide) (by decide)
      (by decide) fun env hc x hF => ?_
  have hb := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.or (.int (.var "m")) (.gt (.var "g") (.int 0))) (by
      simp [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase]))
  simp only [rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase, rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansion, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hb hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨h4, h5⟩ := U.mul_pow_of_int_or_pos L.alg hb h1
  have h6 := L.alg.ne_zero _ _ h4
  have h7 : P.pow x (m + 2) = P.pow x m * x ^ 2 := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := m) (q := m + 2) 2 (L.pow.ne_zero _ _ h4) (by push_cast; rfl)]; norm_cast
  refine ⟨⟨⟨h1, h4, h6⟩, ⟨⟨h1, h2⟩, h3⟩, ⟨L.pow.defined_of_eq_add_int (p := m) 2 h4 (by push_cast; rfl),
      h2⟩, h3⟩, ?_,
    hasDerivAt_const _ _, ?_⟩
  · rw [h7]; field_simp
  · simpa [mul_assoc] using
      (U.hasDerivAt_zero_scaled_pow_ratio L.pow L.alg hb (f := fun w => w) continuousAt_id h1).const_mul f

theorem rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase_holds_real : rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase.HoldsForAllExponents .real :=
  rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase_holds_of_laws InterpretationLaws.real PowerDefinedOfPositiveScaleLaw.real

theorem rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase_holds_complex : rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase.HoldsForAllExponents .complex
    := .of_off_all_cuts (by decide) <|
  rubi01_01_02_06Rule019XPowerTimesTwoQuadraticBinomialPowersTimesQuadraticBinomialExpansionIntegerOrPositiveCase_holds_of_laws InterpretationLaws.complex PowerDefinedOfPositiveScaleLaw.complex

end OSR.Rubi
