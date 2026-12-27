module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedLocallyConstantFactor
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.ExpandedFactors

@[expose] public section
noncomputable section

/-! # Combine real sine radicals instead of negating one radicand -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace RealCombinedSineRadical

def s := Expr.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))
def root (u : Expr) := Expr.app2 .root u (.int 2)
def inv (u : Expr) := Expr.pow u (.int (-1))
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def lin (a b : String) := Expr.app2 .add (.var a) (mul (.var b) s)

def chart (r : CalculusRule) (id : String) (G : Expr) : CalculusRule :=
  { r with
    id := id
    x := "x"
    result := .var "I1"
    integrals := [("I1", G)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Combine two real radicals without introducing a negative radicand"
    conditions := [] }

private theorem inverse_domain (u : ℝ) :
    ((∃ n : ℤ, (-1 : ℝ) = n ∧ (n < 0 → u ≠ 0)) ∨ RealPowerIsDefined u (-1)) ↔ u ≠ 0 := by
  constructor
  · rintro (⟨n, hn, h⟩ | h)
    · have hn' : n = -1 := by exact_mod_cast hn.symm
      exact h (by omega)
    · exact h.ne_zero
  · intro h
    exact .inr (by simpa using RealPowerIsDefined.of_int_exponent h (-1))

open Lean.Parser.Tactic in
macro "read_combined_radicals" loc:(location)? : tactic =>
  `(tactic| simp [chart, s, lin, RealCombinedSineRadical.root, RealCombinedSineRadical.inv,
    RealCombinedSineRadical.mul, RealCombinedSineRadical.div, DefinedWithPowers, evalWithPowers,
    Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    intValue?_eq_some_iff, pow_defined_iff_real, realWithHeads_pow, Real.rpow_neg_one, inverse_domain,
    -mul_eq_zero, -not_or] $[$loc]?)

private theorem quotient {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : √v ≠ 0) :
    (v ≠ 0 ∧ 0 ≤ u / v) ∧ √(u / v) = √u * (√v)⁻¹ := by
  exact ⟨⟨fun h0 => h (by simp [h0]), div_nonneg hu hv⟩, by rw [Real.sqrt_div hu, div_eq_mul_inv]⟩

private theorem reciprocal_product {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : √u * √v ≠ 0) :
    (0 ≤ u * v ∧ √(u * v) ≠ 0) ∧ (√(u * v))⁻¹ = (√u * √v)⁻¹ := by
  exact ⟨⟨mul_nonneg hu hv, by rwa [Real.sqrt_mul hu]⟩, by rw [Real.sqrt_mul hu]⟩

private theorem holds_78 (E : HeadInterpretation ℝ) :
    let r := chart rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting
      "integration.rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewritingRealCombinedRadical" (root (div (mul (.var "b") s) (lin "c" "d")))
    r.HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) r.body := by
  refine reductionHoldsForAllExponents_of_same_value (by decide) fun env _ x h => ?_
  simp only [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting] at h ⊢
  read_combined_radicals at h ⊢
  exact quotient h.1 h.2.1 h.2.2

private theorem holds_82 (E : HeadInterpretation ℝ) :
    let r := chart rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting
      "integration.rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewritingRealCombinedRadical" (root (div (lin "a" "b") (lin "c" "d")))
    r.HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) r.body := by
  refine reductionHoldsForAllExponents_of_same_value (by decide) fun env _ x h => ?_
  simp only [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting] at h ⊢
  read_combined_radicals at h ⊢
  exact quotient h.1 h.2.1 h.2.2

private theorem holds_87 (E : HeadInterpretation ℝ) :
    let r := chart rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting
      "integration.rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingRealCombinedRadical" (inv (root (mul (lin "a" "b") (mul (.var "d") s))))
    r.HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) r.body := by
  refine reductionHoldsForAllExponents_of_same_value (by decide) fun env _ x h => ?_
  simp only [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting] at h ⊢
  read_combined_radicals at h ⊢
  simpa using reciprocal_product h.1.1 h.1.2 h.2

private theorem holds_89 (E : HeadInterpretation ℝ) :
    let r := chart rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting
      "integration.rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewritingRealCombinedRadical" (inv (root (mul (lin "a" "b") (lin "c" "d"))))
    r.HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) r.body := by
  refine reductionHoldsForAllExponents_of_same_value (by decide) fun env _ x h => ?_
  simp only [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting] at h ⊢
  read_combined_radicals at h ⊢
  simpa using reciprocal_product h.1.1 h.1.2 h.2

end RealCombinedSineRadical

open RealCombinedSineRadical

/-- Combine the radicals while preserving the real source domain. -/
def rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewritingRealCombinedRadical : CalculusRule :=
  chart rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting
    "integration.rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewritingRealCombinedRadical" (root (div (mul (.var "b") s) (lin "c" "d")))

def rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewritingRealCombinedRadical.heads : List HeadSemantics := []

theorem rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewritingRealCombinedRadical_holds_real :
    rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewritingRealCombinedRadical.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewritingRealCombinedRadical.heads .real :=
  ⟨by simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewritingRealCombinedRadical.heads, AllHeadsHaveMeaning], fun E _ => holds_78 E⟩

private theorem combined_radical_instance_78 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewritingRealCombinedRadical
    let env : String → ℝ := fun v => if v = "e" then Real.pi / 6 else if v = "x" then 0 else if v = "c" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewritingRealCombinedRadical, rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting]
  read_combined_radicals
  norm_num [Real.sin_pi_div_six, Real.sqrt_eq_zero']

/-- Combine the radicals while preserving the real source domain. -/
def rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewritingRealCombinedRadical : CalculusRule :=
  chart rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting
    "integration.rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewritingRealCombinedRadical" (root (div (lin "a" "b") (lin "c" "d")))

def rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewritingRealCombinedRadical.heads : List HeadSemantics := []

theorem rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewritingRealCombinedRadical_holds_real :
    rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewritingRealCombinedRadical.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewritingRealCombinedRadical.heads .real :=
  ⟨by simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewritingRealCombinedRadical.heads, AllHeadsHaveMeaning], fun E _ => holds_82 E⟩

private theorem combined_radical_instance_82 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewritingRealCombinedRadical
    let env : String → ℝ := fun v => if v = "e" then Real.pi / 6 else if v = "x" then 0 else if v = "c" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewritingRealCombinedRadical, rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting]
  read_combined_radicals
  norm_num [Real.sin_pi_div_six, Real.sqrt_eq_zero']

/-- Combine the radicals while preserving the real source domain. -/
def rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingRealCombinedRadical : CalculusRule :=
  chart rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting
    "integration.rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingRealCombinedRadical" (inv (root (mul (lin "a" "b") (mul (.var "d") s))))

def rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingRealCombinedRadical.heads : List HeadSemantics := []

theorem rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingRealCombinedRadical_holds_real :
    rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingRealCombinedRadical.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingRealCombinedRadical.heads .real :=
  ⟨by simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingRealCombinedRadical.heads, AllHeadsHaveMeaning], fun E _ => holds_87 E⟩

private theorem combined_radical_instance_87 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingRealCombinedRadical
    let env : String → ℝ := fun v => if v = "e" then Real.pi / 6 else if v = "x" then 0 else if v = "c" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingRealCombinedRadical, rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting]
  read_combined_radicals
  norm_num [Real.sin_pi_div_six, Real.sqrt_eq_zero']

/-- Combine the radicals while preserving the real source domain. -/
def rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewritingRealCombinedRadical : CalculusRule :=
  chart rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting
    "integration.rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewritingRealCombinedRadical" (inv (root (mul (lin "a" "b") (lin "c" "d"))))

def rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewritingRealCombinedRadical.heads : List HeadSemantics := []

theorem rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewritingRealCombinedRadical_holds_real :
    rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewritingRealCombinedRadical.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewritingRealCombinedRadical.heads .real :=
  ⟨by simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewritingRealCombinedRadical.heads, AllHeadsHaveMeaning], fun E _ => holds_89 E⟩

private theorem combined_radical_instance_89 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewritingRealCombinedRadical
    let env : String → ℝ := fun v => if v = "e" then Real.pi / 6 else if v = "x" then 0 else if v = "c" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewritingRealCombinedRadical, rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting]
  read_combined_radicals
  norm_num [Real.sin_pi_div_six, Real.sqrt_eq_zero']

end OSR.Rubi
