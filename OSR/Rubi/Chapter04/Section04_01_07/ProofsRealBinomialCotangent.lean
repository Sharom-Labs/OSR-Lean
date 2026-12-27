module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRule044AndVersion4_16Rule018
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # A real rational chart for the reciprocal of an even sine binomial -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealEvenSineBinomial

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def a := Expr.var "a"
def b := Expr.var "b"
def f := Expr.var "f"
def n := Expr.var "n"
def z := add (.var "e") (mul f (.var "x"))
def half := div n (.int 2)
def quad := add (.int 1) (.pow (.var "x") (.int 2))
def binom (v : Expr) := add a (mul b v)

def chart (rule : CalculusRule) : CalculusRule :=
  { rule with
    shape := .antiderivSubst
    body := div (.int 1) (binom (.pow (.app1 .sin z) n))
    result := mul (div (.int (-1)) f) (.var "I1")
    integrals := [("I1", div (.int 1) (mul quad (binom (.pow quad (.app1 .neg half)))))]
    substs := [("I1", .app1 .cot z)]
    description := "Rational real cotangent substitution for an even sine binomial"
    conditions := [.int half, .ne f (.int 0)] }

private theorem sine_even {z n : ℝ} {k : ℤ} (hz : Real.sin z ≠ 0) (hn : n / 2 = k) :
    Real.sin z ^ n = (1 + Real.cot z ^ 2) ^ (-(n / 2)) := by
  have hx : n = ((2 * k : ℤ) : ℝ) := by push_cast; linarith
  have hq : 1 + Real.cot z ^ 2 = (Real.sin z ^ 2)⁻¹ := by
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hz]
    nlinarith [Real.sin_sq_add_cos_sq z]
  rw [hq, hn, hx, Real.rpow_intCast, zpow_mul, ← Int.cast_neg, Real.rpow_intCast, zpow_neg, inv_zpow, inv_inv]
  norm_num

open Lean.Parser.Tactic in
macro "read_even_sine" loc:(location)? : tactic =>
  `(tactic| simp [chart, binom, half, quad, z, RealEvenSineBinomial.add, RealEvenSineBinomial.mul,
    RealEvenSineBinomial.div, RealEvenSineBinomial.a, RealEvenSineBinomial.b, RealEvenSineBinomial.f,
    RealEvenSineBinomial.n, ConditionHoldsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers,
    substitutedValueAtWithPowers, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, intValue_real_two] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) (rule : CalculusRule) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" (chart rule).conditions (chart rule).body
      (chart rule).result (chart rule).integrals (chart rule).substs := by
  refine substitutionHoldsForAllExponents_of_local ?_
  intro env hc x hF
  read_even_sine at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨⟨k, hk⟩, hf⟩ := hc
  have H := hF.1.mono fun _ hv => hv.ne_zero
  have hD := (TrigStrictDerivativeLaws.realWithHeads E).hasStrictDerivAt_cot_linear
    (TrigAndExpLaws.realWithHeads E) H.self_of_nhds
  have hq (v : ℝ) : 0 < 1 + Real.cot (e + f*v)^2 := by positivity
  have hN : ∀ᶠ v in 𝓝 x, a + b * (1 + Real.cot (e + f*v)^2) ^ (-(n/2)) ≠ 0 := (H.and hF.2).mono fun v ⟨hv, hB⟩ => by simpa only [← sine_even hv hk] using hB
  refine ⟨H, (-1) / f, -(f * (1+Real.cot (e+f*x)^2)), hD, neg_ne_zero.mpr (by positivity), ?_, ?_, ?_⟩
  · exact ⟨.of_forall fun v => .inl (hq v), ⟨.of_forall fun v => (hq v).ne', hN⟩⟩
  · rw [← sine_even H.self_of_nhds hk]
    field_simp [hf, (hq x).ne']
  · intro Φ v
    simp [hf]

end RealEvenSineBinomial

/-- Substitute cotangent to obtain a rational integrand with no complex roots of unity. -/
def rubi04_01_07Rule044OneOverBinomialInSinRewritingRealCotangent : CalculusRule :=
  { RealEvenSineBinomial.chart rubi04_01_07Rule044OneOverBinomialInSinRewriting with id := "integration.rubi04_01_07Rule044OneOverBinomialInSinRewritingRealCotangent" }

def rubi04_01_07Rule044OneOverBinomialInSinRewritingRealCotangent.heads : List HeadSemantics := []

theorem rubi04_01_07Rule044OneOverBinomialInSinRewritingRealCotangent_holds_real :
    rubi04_01_07Rule044OneOverBinomialInSinRewritingRealCotangent.HoldsForAllExponentsWithHeads rubi04_01_07Rule044OneOverBinomialInSinRewritingRealCotangent.heads .real :=
  ⟨by simp [rubi04_01_07Rule044OneOverBinomialInSinRewritingRealCotangent.heads, AllHeadsHaveMeaning], fun E _ => RealEvenSineBinomial.holds E rubi04_01_07Rule044OneOverBinomialInSinRewriting⟩

/-- With `n=6, a=-1, b=f=1, e=π/6, x=0` the integrand has nonzero derivative. -/
private theorem binomial_cotangent_instance_current :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_07Rule044OneOverBinomialInSinRewritingRealCotangent
    let env : String → ℝ := fun v => if v = "e" then Real.pi / 6 else if v = "x" then 0
      else if v = "a" then -1 else if v = "n" then 6 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_07Rule044OneOverBinomialInSinRewritingRealCotangent]
  read_even_sine
  norm_num [RealPowerIsDefined, Real.sin_pi_div_six, Real.rpow_natCast_mul]
  exact ⟨3, by norm_num⟩

/-- Substitute cotangent to obtain a rational integrand with no complex roots of unity. -/
def rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewritingRealCotangent : CalculusRule :=
  { RealEvenSineBinomial.chart rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewriting with id := "integration.rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewritingRealCotangent" }

def rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewritingRealCotangent.heads : List HeadSemantics := []

theorem rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewritingRealCotangent_holds_real :
    rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewritingRealCotangent.HoldsForAllExponentsWithHeads rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewritingRealCotangent.heads .real :=
  ⟨by simp [rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewritingRealCotangent.heads, AllHeadsHaveMeaning], fun E _ => RealEvenSineBinomial.holds E rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewriting⟩

/-- With `n=6, a=-1, b=f=1, e=π/6, x=0` the integrand has nonzero derivative. -/
private theorem binomial_cotangent_instance_legacy :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewritingRealCotangent
    let env : String → ℝ := fun v => if v = "e" then Real.pi / 6 else if v = "x" then 0
      else if v = "a" then -1 else if v = "n" then 6 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewritingRealCotangent]
  read_even_sine
  norm_num [RealPowerIsDefined, Real.sin_pi_div_six, Real.rpow_natCast_mul]
  exact ⟨3, by norm_num⟩

end OSR.Rubi
