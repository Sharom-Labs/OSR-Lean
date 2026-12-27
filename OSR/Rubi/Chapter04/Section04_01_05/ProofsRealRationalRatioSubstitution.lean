module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules013To014
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Real algebraic charts for powers of sine–cosine ratios -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealRationalTrigRatio

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def div := Expr.app2 .div
def a := Expr.var "a"
def b := Expr.var "b"
def z := add (.var "c") (mul (.var "d") (.var "x"))
def u := add (mul a (.app1 .cos z)) (mul b (.app1 .sin z))
def chart (r : CalculusRule) (cot : Bool) : CalculusRule :=
  let y := Expr.var "x"
  let A := if cot then b else a
  let B := if cot then a else b
  { r with
    shape := .antiderivSubst
    x := "x"
    body := mul (.pow (.app1 (if cot then .sin else .cos) z) (.var "m")) (.pow u (.var "n"))
    result := mul (div (.int (if cot then -1 else 1)) (.var "d")) (.var "I1")
    integrals := [("I1", div (.pow (add A (mul B y)) (.var "n")) (add (.int 1) (.pow y (.int 2))))]
    substs := [("I1", .app1 (if cot then .cot else .tan) z)]
    description := "Real rational tangent or cotangent chart in place of isotropic hypergeometric factorization"
    conditions := [.eq (add (.var "m") (.var "n")) (.int 0), .ne (.var "d") (.int 0)] }

/-- Divide the bases when the source exponents are opposite, without changing their real power domains. -/
theorem ratio_power {u s n : ℝ} (hu : RealPowerIsDefined u n) (hs : RealPowerIsDefined s (-n)) :
    RealPowerIsDefined (u / s) n ∧ (u / s) ^ n = s ^ (-n) * u ^ n := by
  by_cases h : ∃ k : ℤ, n = k
  · obtain ⟨k, rfl⟩ := h
    refine ⟨RealPowerIsDefined.of_int_exponent (div_ne_zero hu.ne_zero hs.ne_zero) k, ?_⟩
    rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, div_zpow, zpow_neg, div_eq_mul_inv, mul_comm]
  · have hp := hu.pos h
    have hq := hs.pos fun ⟨k, hk⟩ => h ⟨-k, by rw [Int.cast_neg, ← hk, neg_neg]⟩
    refine ⟨.inl (div_pos hp hq), ?_⟩
    rw [Real.div_rpow hp.le hq.le, Real.rpow_neg hq.le, div_eq_mul_inv, mul_comm]

open Lean.Parser.Tactic in
macro "read_ratio_subst" loc:(location)? : tactic =>
  `(tactic| simp [chart, u, z, RealRationalTrigRatio.add, RealRationalTrigRatio.mul, RealRationalTrigRatio.div,
    RealRationalTrigRatio.a, RealRationalTrigRatio.b, ConditionHoldsWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, DefinedWithPowers,
    evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, intValue_real_two, intValue_real_neg_one] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (cot : Bool) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" (chart r cot).conditions (chart r cot).body
      (chart r cot).result (chart r cot).integrals (chart r cot).substs := by
  refine substitutionHoldsForAllExponents_of_local ?_
  cases cot <;> (intro env hc x hF; read_ratio_subst at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
    obtain ⟨hm, hd⟩ := hc
    have em : m = -n := by linarith
    subst m
    have H := hF.1.mono fun _ hv => hv.ne_zero
  case false =>
    have hD := (TrigStrictDerivativeLaws.realWithHeads E).hasStrictDerivAt_tan_linear
      (TrigAndExpLaws.realWithHeads E) H.self_of_nhds
    have Q (v : ℝ) (hv : Real.cos (c+d*v) ≠ 0) :
        (a * Real.cos (c+d*v) + b * Real.sin (c+d*v)) / Real.cos (c+d*v) = a + b * Real.tan (c+d*v) := by
      rw [Real.tan_eq_sin_div_cos]; field_simp
    have hP := (H.and (hF.2.and hF.1)).mono fun v ⟨hv, hU, hS⟩ => Q v hv ▸ ratio_power hU hS
    refine ⟨H, 1 / d, d * (1 + Real.tan (c+d*x)^2), hD, by positivity, ?_, ?_, ?_⟩
    · exact ⟨hP.mono fun _ hv => hv.1, .of_forall fun v => (by positivity : 0 < 1 + Real.tan (c+d*v)^2).ne'⟩
    · rw [hP.self_of_nhds.2]
      field_simp [hd, (by positivity : 0 < 1 + Real.tan (c+d*x)^2).ne']
    · intro Φ v
      simp [hd, one_div]
  case true =>
    have hD := (TrigStrictDerivativeLaws.realWithHeads E).hasStrictDerivAt_cot_linear
      (TrigAndExpLaws.realWithHeads E) H.self_of_nhds
    have Q (v : ℝ) (hv : Real.sin (c+d*v) ≠ 0) :
        (a * Real.cos (c+d*v) + b * Real.sin (c+d*v)) / Real.sin (c+d*v) = b + a * Real.cot (c+d*v) := by
      rw [Real.cot_eq_cos_div_sin]; field_simp; ring
    have hP := (H.and (hF.2.and hF.1)).mono fun v ⟨hv, hU, hS⟩ => Q v hv ▸ ratio_power hU hS
    refine ⟨H, (-1) / d, -(d * (1 + Real.cot (c+d*x)^2)), hD, neg_ne_zero.mpr (by positivity), ?_, ?_, ?_⟩
    · exact ⟨hP.mono fun _ hv => hv.1, .of_forall fun v => (by positivity : 0 < 1 + Real.cot (c+d*v)^2).ne'⟩
    · rw [hP.self_of_nhds.2]
      field_simp [hd, (by positivity : 0 < 1 + Real.cot (c+d*x)^2).ne']
    · intro Φ v
      simp [hd]

end RealRationalTrigRatio

/-- Turn the ratio into an affine power in a real rational chart. -/
def rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution : CalculusRule :=
  { RealRationalTrigRatio.chart rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedForm true with
    id := "integration.rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution" }

def rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution.heads : List HeadSemantics := []

theorem rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution_holds_real :
    rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution.HoldsForAllExponentsWithHeads rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution.heads .real :=
  ⟨by simp [rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution.heads, AllHeadsHaveMeaning],
    fun E _ => RealRationalTrigRatio.holds E rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedForm true⟩

private theorem ratio_subst_instance_13 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution
    let env : String → ℝ := fun v => if v = "c" then Real.pi / 2 else if v = "x" then 0 else if v = "m" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_05Rule013SinPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution]
  read_ratio_subst
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Turn the ratio into an affine power in a real rational chart. -/
def rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution : CalculusRule :=
  { RealRationalTrigRatio.chart rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedForm false with
    id := "integration.rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution" }

def rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution.heads : List HeadSemantics := []

theorem rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution_holds_real :
    rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution.HoldsForAllExponentsWithHeads rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution.heads .real :=
  ⟨by simp [rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution.heads, AllHeadsHaveMeaning],
    fun E _ => RealRationalTrigRatio.holds E rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedForm false⟩

private theorem ratio_subst_instance_14 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution
    let env : String → ℝ := fun v => if v = "c" then 0 else if v = "x" then 0 else if v = "m" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_05Rule014CosPowerTimesPowerOfLinearInCosAndSinClosedFormRealRatioSubstitution]
  read_ratio_subst
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

end OSR.Rubi
