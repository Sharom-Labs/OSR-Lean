module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
public import OSR.Toolkit.BasePowers
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- 4.1.1.1 #10 with a positive `b` or an integer exponent. -/
def rubi04_01_01_01Rule010SinPowerRewritingNondegenerate : CalculusRule := {rubi04_01_01_01Rule010SinPowerRewriting with
  id := rubi04_01_01_01Rule010SinPowerRewriting.id ++ "Nondegenerate"
  conditions := rubi04_01_01_01Rule010SinPowerRewriting.conditions ++ [.or (.int (.var "n")) (.gt (.var "b") (.int 0))]}

theorem rubi04_01_01_01Rule010SinPowerRewritingNondegenerate_holds_of_laws (L : InterpretationLaws I P) (U : PowerDefinedOfPositiveScaleLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule010SinPowerRewritingNondegenerate.conditions rubi04_01_01_01Rule010SinPowerRewritingNondegenerate.body
        rubi04_01_01_01Rule010SinPowerRewritingNondegenerate.result rubi04_01_01_01Rule010SinPowerRewritingNondegenerate.integrals := by
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hb := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.or (.int (.var "n")) (.gt (.var "b") (.int 0))) (by
      simp [rubi04_01_01_01Rule010SinPowerRewritingNondegenerate]))
  simp only [rubi04_01_01_01Rule010SinPowerRewritingNondegenerate, rubi04_01_01_01Rule010SinPowerRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hb hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨h1, h2⟩ := U.mul_pow_of_int_or_pos L.alg hb hF
  have h3 := L.alg.ne_zero _ _ h1
  refine ⟨⟨hF, h1, h3⟩, h1, by field_simp, ?_⟩
  exact U.hasDerivAt_zero_scaled_pow_ratio L.pow L.alg hb ((L.fn.sin _).continuousAt.comp
    (hasStrictDerivAt_affine c d x).hasDerivAt.continuousAt) hF

theorem rubi04_01_01_01Rule010SinPowerRewritingNondegenerate_holds_real : rubi04_01_01_01Rule010SinPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule010SinPowerRewritingNondegenerate_holds_of_laws InterpretationLaws.real PowerDefinedOfPositiveScaleLaw.real

theorem rubi04_01_01_01Rule010SinPowerRewritingNondegenerate_holds_complex : rubi04_01_01_01Rule010SinPowerRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_01Rule010SinPowerRewritingNondegenerate_holds_of_laws InterpretationLaws.complex PowerDefinedOfPositiveScaleLaw.complex

end OSR.Rubi
