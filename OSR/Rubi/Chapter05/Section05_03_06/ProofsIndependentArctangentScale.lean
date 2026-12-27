module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078WithFunctionFactor
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReciprocalPowerFactor
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Factoring a reciprocal binomial independently of its arctangent weight -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem reciprocal_factor_real (E : HeadInterpretation ℝ) {c d p x : ℝ}
    (hx : x ≠ 0) (hd : d ≠ 0) (h : RealPowerIsDefined (c + d * x⁻¹) p)
    (guard : (∃ k : ℤ, p = k) ∨ (0 < d ∧ c ≤ 0)) :
    (RealPowerIsDefined x p ∧ x ^ p ≠ 0) ∧ RealPowerIsDefined (1 + c * x * d⁻¹) p ∧
      RealPowerIsDefined d p ∧ d ^ p * (x ^ p)⁻¹ * (1 + c * x * d⁻¹) ^ p = (c + d * x⁻¹) ^ p := by
  by_cases hi : ∃ k : ℤ, p = k
  · obtain ⟨k, rfl⟩ := hi
    exact (InterpretationLaws.realWithHeads E).pow_add_mul_inv_eq_mul k hx hd h.ne_zero
  have ⟨hdp, hc⟩ := guard.resolve_left hi
  have hb := h.pos hi
  have hxp : 0 < x := by
    by_contra! hn
    have hn' := lt_of_le_of_ne hn hx
    linarith [mul_neg_of_pos_of_neg hdp (inv_lt_zero.mpr hn')]
  have he : 1 + c * x * d⁻¹ = x * d⁻¹ * (c + d * x⁻¹) := by
    field_simp
    ring
  have hf : 0 < 1 + c * x * d⁻¹ := he ▸ mul_pos (mul_pos hxp (inv_pos.mpr hdp)) hb
  refine ⟨⟨Or.inl hxp, (Real.rpow_pos_of_pos hxp _).ne'⟩, Or.inl hf, Or.inl hdp, ?_⟩
  rw [he, Real.mul_rpow (by positivity) hb.le, Real.mul_rpow hxp.le (by positivity), Real.inv_rpow hdp.le]
  field_simp [(Real.rpow_pos_of_pos hxp p).ne', (Real.rpow_pos_of_pos hdp p).ne']

/-- The arctangent factor does not constrain the reciprocal binomial. -/
def rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingIndependentScaleReal : CalculusRule :=
  { rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor with
    id := "integration.rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingIndependentScaleReal"
    conditions := [.ne (.var "d") (.int 0),
      .or (.int (.var "p")) (.gt (.var "d") (.int 0)),
      .or (.int (.var "p")) (.ge (.int 0) (.var "c"))]
    description := "Real reciprocal binomial factorization with an independent arctangent scale" }

def rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingIndependentScaleReal.heads : List HeadSemantics := []

theorem rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingIndependentScaleReal_holds_real :
    rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingIndependentScaleReal.HoldsForAllExponentsWithHeads
      rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingIndependentScaleReal.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingIndependentScaleReal.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingIndependentScaleReal,
    rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor,
    rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, pow_defined_iff_real] at hc hF ⊢
  have hguard : (∃ k : ℤ, env "p" = k) ∨ (0 < env "d" ∧ env "c" ≤ 0) := by
    by_cases hi : ∃ k : ℤ, env "p" = k
    · exact Or.inl hi
    · exact Or.inr ⟨hc.2.1.resolve_left hi,
        (hc.2.2.resolve_left hi).elim le_of_lt (fun h => h.symm.le)⟩
  have hx0 : x ≠ 0 := by tauto
  have hb : RealPowerIsDefined (env "c" + env "d" * x⁻¹) (env "p") := hF.1.2.2
  obtain ⟨hX, hQ, hD, he⟩ := reciprocal_factor_real E hx0 hc.1 hb hguard
  refine ⟨by aesop, hD, ?_⟩
  simp only [assignmentWithIntegrals, exprValue, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, Function.update, String.reduceEq,
    ↓reduceIte, dite_false, dite_true, Int.cast_one, Int.cast_neg, zpow_neg, zpow_one, realWithHeads_pow]
  linear_combination (E.fn "u" [x] * Real.exp (env "n" * Real.arctan (env "a" * x))) * he

/-- A fractional power and a nonconstant factor, outside the old coefficient equation. -/
private theorem independent_scale_instance :
    let E := realFunctionsOfHeads (fun _ x => x)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s =>
      if s = "p" then 1/2 else if s = "c" then -1 else if s = "d" then 3 else if s = "x" then 2 else 1
    let r := rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingIndependentScaleReal
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingIndependentScaleReal, rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewritingFunctionFactor,
    rubi05_03_06Rule007FunctionTimesBinomialPowerTimesExpOfArctanRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, realFunctionsOfHeads,
    pow_defined_iff_real, RealPowerIsDefined, realWithHeads_pow, Real.rpow_neg_one]

end OSR.Rubi
