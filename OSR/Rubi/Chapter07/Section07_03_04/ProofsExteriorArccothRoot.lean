module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules013To029WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules083To096WithPowersOfLinearInArccothOrArctanh
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Real square-root factors in two arccoth integrals -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem exterior_root_factor {c d e x : ℝ} (he : c ^ 2 * d + e = 0)
    (hd : 0 < -d) (hQ : 0 < d + e * x ^ 2) :
    0 < c ^ 2 * x ^ 2 - 1 ∧
      Real.sqrt (d + e * x ^ 2) = Real.sqrt (-d) * Real.sqrt (c ^ 2 * x ^ 2 - 1) := by
  have h : d + e * x ^ 2 = -d * (c ^ 2 * x ^ 2 - 1) := by linear_combination x ^ 2 * he
  rw [h] at hQ ⊢
  exact ⟨pos_of_mul_pos_right hQ hd.le, Real.sqrt_mul hd.le _⟩

/-- Extract `1 / √(-d)` rather than an undefined square root of `1 - c² x²`. -/
def rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingExteriorReal : CalculusRule :=
  { rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewriting with
    id := "integration.rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingExteriorReal"
    result := .app2 .mul (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "d")) (.int 2)) (.int (-1))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .root (.app2 .sub (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 1)) (.int 2)) (.int (-1)))))]
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .gt (.int 0) (.var "d")]
    offCutComplex := []
    description := "Real square-root factor on the exterior arccoth domain" }

def rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingExteriorReal.heads : List HeadSemantics := []

theorem rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingExteriorReal_holds_real :
    rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingExteriorReal.HoldsForAllExponentsWithHeads rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingExteriorReal.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingExteriorReal.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingExteriorReal, rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at hc hF ⊢
  have hd : 0 < -env "d" := by linarith [hc.2]
  have hQ : 0 < env "d" + env "e" * x ^ 2 := by
    have hq : 0 ≤ env "d" + env "e" * x ^ 2 := by tauto
    have hq₀ : env "d" + env "e" * x ^ 2 ≠ 0 := by
      intro h
      simp [h] at hF
    exact lt_of_le_of_ne hq (Ne.symm hq₀)
  obtain ⟨hpos, hs⟩ := exterior_root_factor hc.1 hd hQ
  have hd₀ : Real.sqrt (-env "d") ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hs₀ : Real.sqrt ((env "c") ^ 2 * x ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  simp only [neg_one_mul, assignmentWithIntegrals, String.reduceEq, ↓reduceIte]
  have hv : 0 ≤ env "c" ^ 2 * x ^ 2 - 1 := hpos.le
  refine ⟨by simp only [sub_nonneg] at hv ⊢; aesop, ⟨⟨hF.2.1.1, hd.le⟩, hd₀⟩, ?_⟩
  rw [hs]
  simp only [exprValue, Function.update, String.reduceEq, ↓reduceIte, dite_false, dite_true, pow_one,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, zpow_neg, zpow_one, zpow_ofNat, mul_inv_rev]
  ring

/-- Extract `1 / √(-d)` rather than an undefined square root of `1 - c² x²`. -/
def rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingExteriorReal : CalculusRule :=
  { rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewriting with
    id := "integration.rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingExteriorReal"
    result := .app2 .mul (.pow (.app2 .root (.app2 .mul (.int (-1)) (.var "d")) (.int 2)) (.int (-1))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .mul (.var "x") (.app2 .root (.app2 .sub (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int 1)) (.int 2))) (.int (-1)))))]
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0), .gt (.int 0) (.var "d")]
    offCutComplex := []
    description := "Real square-root factor on the exterior arccoth domain" }

def rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingExteriorReal.heads : List HeadSemantics := []

theorem rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingExteriorReal_holds_real :
    rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingExteriorReal.HoldsForAllExponentsWithHeads rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingExteriorReal.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingExteriorReal.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingExteriorReal, rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewriting] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] at hc hF ⊢
  have hd : 0 < -env "d" := by linarith [hc.2]
  have hQ : 0 < env "d" + env "e" * x ^ 2 := by
    have hq : 0 ≤ env "d" + env "e" * x ^ 2 := by tauto
    have hq₀ : env "d" + env "e" * x ^ 2 ≠ 0 := by
      intro h
      simp [h] at hF
    exact lt_of_le_of_ne hq (Ne.symm hq₀)
  obtain ⟨hpos, hs⟩ := exterior_root_factor hc.1 hd hQ
  have hd₀ : Real.sqrt (-env "d") ≠ 0 := (Real.sqrt_pos.2 hd).ne'
  have hs₀ : Real.sqrt ((env "c") ^ 2 * x ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  simp only [neg_one_mul, assignmentWithIntegrals, String.reduceEq, ↓reduceIte]
  have hv : 0 ≤ env "c" ^ 2 * x ^ 2 - 1 := hpos.le
  refine ⟨by simp only [sub_nonneg] at hv ⊢; aesop, ⟨⟨hF.2.1.1, hd.le⟩, hd₀⟩, ?_⟩
  rw [hs]
  simp only [exprValue, Function.update, String.reduceEq, ↓reduceIte, dite_false, dite_true, pow_one,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, zpow_neg, zpow_one, zpow_ofNat, mul_inv_rev]
  ring

private def exteriorSample (sign : Bool) : String → ℝ
  | "x" => if sign then 2 else -2
  | "c" | "a" | "p" => 1
  | "d" => -4
  | "e" => 4
  | _ => 0

private theorem exterior_instance_028 (sign : Bool) :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := exteriorSample sign
    let r := rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingExteriorReal
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ DefinedWithPowers I P env r.integrals[0]!.2 := by
  cases sign <;> simp only [rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewritingExteriorReal, rubi07_03_04Rule028PowerOfLinearInArccothOverSqrtQuadraticBinomialRewriting,
    List.getElem!_cons_zero, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  all_goals
    read_rule
    norm_num [exteriorSample, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, Real.sqrt_ne_zero', intValue_real_two]

private theorem exterior_instance_096 (sign : Bool) :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env := exteriorSample sign
    let r := rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingExteriorReal
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ DefinedWithPowers I P env r.integrals[0]!.2 := by
  cases sign <;> simp only [rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewritingExteriorReal, rubi07_03_04Rule096PowerOfLinearInArccothOverProductOfXAndSqrtQuadraticBinomialRewriting,
    List.getElem!_cons_zero, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  all_goals
    read_rule
    norm_num [exteriorSample, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, Real.sqrt_ne_zero', intValue_real_two]

end OSR.Rubi
