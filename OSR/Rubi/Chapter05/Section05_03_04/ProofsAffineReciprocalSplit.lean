module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules001To012WithPowersOfLinearInArccotOrArctan
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

/-! # Splitting the reciprocal of an affine factor -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The affine split uses only the constant term in the divisor. -/
def rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm : CalculusRule := { rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion with
  id := "integration.rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:5"
  offCutComplex := []
  conditions := [.ne (.var "d") (.int 0)] }

def rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm.heads : List HeadSemantics := []

private theorem rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm.conditions
      rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm.body rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm.result
      rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm, rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  have hd0 : d ≠ 0 := by tauto
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hf0 := left_ne_zero_of_mul hba0
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, pow_one]
  generalize hx : d + e * t = u at *
  field_simp [hd0, hf0, hbd0]
  subst u
  ring

theorem rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm_holds_real :
    rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm.HoldsForAllExponentsWithHeads rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm.heads], fun E _ =>
    rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm_holds_complex :
    rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm.HoldsForAllExponentsWithHeads rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm.heads], fun E _ =>
    rubi05_03_04Rule005XPowerTimesPowerOfLinearInArctanOverLinearExpansionWithNonzeroConstantTerm_holds_of_laws _ _ (PowerDerivativeLaws.complexWithHeads E)⟩

end OSR.Rubi
