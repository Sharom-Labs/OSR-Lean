module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.ExpandedFactors

@[expose] public section
noncomputable section

/-! # Real sine products with a weighted reciprocal radical -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace RealCombinedWeightedSineRadical

def s := Expr.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
def mul := Expr.app2 .mul
def lin (a b : String) := Expr.app2 .add (.var a) (mul (.var b) s)
def radicand (affine : Bool) := if affine then lin "a" "b" else mul (.var "b") s
def combined (affine : Bool) := Expr.app2 .div (lin "A" "B")
  (.app2 .root (mul (.pow (radicand affine) (.int 3)) (lin "c" "d")) (.int 2))

def chart (r : CalculusRule) (id : String) (affine : Bool) : CalculusRule :=
  { r with
    id := id
    x := "x"
    result := .var "I1"
    integrals := [("I1", combined affine)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Combine the denominator into a single real sine radical"
    conditions := [] }

private theorem three_halves_not_integer (n : ℤ) : ¬(3 * 2⁻¹ : ℝ) = n := by
  intro h
  have hn : (2 : ℝ) * (n : ℝ) = 3 := by linarith
  have hk : (2 : ℤ) * n = 3 := by exact_mod_cast hn
  omega

private theorem positive_three_halves {u : ℝ} :
    ((∃ n : ℤ, (3 * 2⁻¹ : ℝ) = n ∧ (n < 0 → u ≠ 0)) ∨ RealPowerIsDefined u (3 * 2⁻¹)) ↔ 0 < u := by
  constructor
  · rintro (⟨n, h, _⟩ | h)
    · exact (three_halves_not_integer n h).elim
    · exact h.pos (fun ⟨n, hn⟩ => three_halves_not_integer n hn)
  · exact fun h => .inr (.inl h)

private theorem inverse_domain (u : ℝ) :
    ((∃ n : ℤ, (-1 : ℝ) = n ∧ (n < 0 → u ≠ 0)) ∨ RealPowerIsDefined u (-1)) ↔ u ≠ 0 := by
  constructor
  · rintro (⟨n, hn, h⟩ | h)
    · have hn' : n = -1 := by exact_mod_cast hn.symm
      exact h (by omega)
    · exact h.ne_zero
  · exact fun h => .inr (by simpa using RealPowerIsDefined.of_int_exponent h (-1))

private theorem combine_denominator {u v w : ℝ} (hu : 0 < u) (hv : 0 ≤ v)
    (h : u ^ (3 * 2⁻¹ : ℝ) * √v ≠ 0) :
    (√(u ^ 3 * v) ≠ 0 ∧ 0 ≤ u ^ 3 * v) ∧
      w / √(u ^ 3 * v) = w * (√v)⁻¹ * (u ^ (3 * 2⁻¹ : ℝ))⁻¹ := by
  have he : √(u ^ 3 * v) = u ^ (3 * 2⁻¹ : ℝ) * √v := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_natCast u 3, ← Real.rpow_mul hu.le]
    norm_num
  exact ⟨⟨he.symm ▸ h, mul_nonneg (by positivity) hv⟩, by rw [he, div_eq_mul_inv, mul_inv_rev, mul_assoc]⟩

open Lean.Parser.Tactic in
macro "read_weighted_radical" loc:(location)? : tactic =>
  `(tactic| simp [chart, combined, radicand, lin, s, RealCombinedWeightedSineRadical.mul,
    DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_neg_one, Real.rpow_natCast, intValue_real_two, intValue_real_neg_one,
    positive_three_halves, inverse_domain, -mul_eq_zero, -not_or] $[$loc]?)

private theorem holds_30 (E : HeadInterpretation ℝ) :
    let r := chart rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting "integration.rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingRealCombinedRadical" false
    r.HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) r.body := by
  refine reductionHoldsForAllExponents_of_same_value (by decide) fun env _ x h => ?_
  simp only [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting] at h ⊢
  read_weighted_radical at h ⊢
  obtain ⟨⟨hn, hn'⟩, he⟩ := combine_denominator
    (w := env "A" + env "B" * Real.sin (env "e" + env "f" * x)) h.1.1 h.1.2
    (h.2.elim id RealPowerIsDefined.ne_zero)
  refine ⟨⟨⟨Or.inl ⟨3, by norm_num, by omega⟩, hn'⟩, hn⟩, ?_⟩
  simpa only [mul_assoc] using he

private theorem holds_32 (E : HeadInterpretation ℝ) :
    let r := chart rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting "integration.rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingRealCombinedRadical" true
    r.HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) r.body := by
  refine reductionHoldsForAllExponents_of_same_value (by decide) fun env _ x h => ?_
  simp only [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting] at h ⊢
  read_weighted_radical at h ⊢
  obtain ⟨⟨hn, hn'⟩, he⟩ := combine_denominator
    (w := env "A" + env "B" * Real.sin (env "e" + env "f" * x)) h.1.1 h.1.2
    (h.2.elim id RealPowerIsDefined.ne_zero)
  refine ⟨⟨⟨Or.inl ⟨3, by norm_num, by omega⟩, hn'⟩, hn⟩, ?_⟩
  simpa only [mul_assoc] using he

end RealCombinedWeightedSineRadical

open RealCombinedWeightedSineRadical

/-- Preserve the affine numerator and combine the two denominator radicals. -/
def rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingRealCombinedRadical : CalculusRule :=
  chart rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting "integration.rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingRealCombinedRadical" false

def rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingRealCombinedRadical.heads : List HeadSemantics := []

theorem rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingRealCombinedRadical_holds_real :
    rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingRealCombinedRadical.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingRealCombinedRadical.heads .real :=
  ⟨by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingRealCombinedRadical.heads, AllHeadsHaveMeaning], fun E _ => holds_30 E⟩

private theorem combined_weighted_radical_instance_30 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingRealCombinedRadical
    let env : String → ℝ := fun v => if v = "e" then Real.pi / 6 else if v = "x" then 0 else if v = "c" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewritingRealCombinedRadical, rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  read_weighted_radical
  norm_num [Real.sin_pi_div_six, Real.sqrt_eq_zero']
  exact Or.inr (Or.inl (by norm_num))

/-- Preserve the affine numerator and combine the two denominator radicals. -/
def rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingRealCombinedRadical : CalculusRule :=
  chart rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting "integration.rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingRealCombinedRadical" true

def rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingRealCombinedRadical.heads : List HeadSemantics := []

theorem rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingRealCombinedRadical_holds_real :
    rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingRealCombinedRadical.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingRealCombinedRadical.heads .real :=
  ⟨by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingRealCombinedRadical.heads, AllHeadsHaveMeaning], fun E _ => holds_32 E⟩

private theorem combined_weighted_radical_instance_32 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingRealCombinedRadical
    let env : String → ℝ := fun v => if v = "e" then Real.pi / 6 else if v = "x" then 0 else if v = "c" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewritingRealCombinedRadical, rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  read_weighted_radical
  norm_num [Real.sin_pi_div_six, Real.sqrt_eq_zero']

end OSR.Rubi
