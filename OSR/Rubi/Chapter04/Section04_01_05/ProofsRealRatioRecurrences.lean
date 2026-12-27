module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.Rubi.Chapter04.Section04_01_05.ProofsRealRationalRatioSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Raise or lower a real sine–cosine ratio power by its full quadratic -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealTrigRatioRecurrence

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def sub := Expr.app2 .sub
def div := Expr.app2 .div
def sq (v : Expr) := Expr.pow v (.int 2)
def a := Expr.var "a"
def b := Expr.var "b"
def d := Expr.var "d"
def m := Expr.var "m"
def n := Expr.var "n"
def z := add (.var "c") (mul d (.var "x"))
def u := add (mul a (.app1 .cos z)) (mul b (.app1 .sin z))
def order (k : ℤ) := add n (.int k)
def v (cot : Bool) := add (if cot then b else a) (mul (if cot then a else b) (.app1 (if cot then .cot else .tan) z))
def p (cot : Bool) (k : ℤ) := Expr.pow (v cot) (order k)
def Δ := add (sq a) (sq b)
def signedSlope (cot : Bool) := if cot then .app1 .neg d else d

def chart (rule : CalculusRule) (cot raiseOrder : Bool) : CalculusRule :=
  let k : ℤ := if raiseOrder then 1 else -1
  let offset := if cot then b else a
  let scale := if cot then a else b
  let term := mul (div scale (mul (signedSlope cot) (order k))) (p cot k)
  let tail := mul (mul (.int 2) offset) (.var "I1")
  { rule with
    shape := .antiderivRec
    x := "x"
    body := mul (.pow (.app1 (if cot then .sin else .cos) z) m) (.pow u n)
    result := if raiseOrder then div (add term (sub tail (.var "I2"))) Δ
      else add term (sub tail (mul Δ (.var "I2")))
    integrals := [("I1", p cot k), ("I2", p cot (2*k))]
    description := "Real sine or cosine ratio recurrence including the quadratic constant"
    conditions := [.eq (add m n) (.int 0), .ne d (.int 0), .ne (order k) (.int 0)] }

private theorem lower {Y : ℝ → ℝ} {a b d n t x : ℝ} {Φ Ψ : ℝ → ℝ}
    (hY : Y x = a + b*t) (h : HasDerivAt Y (b * d * (1+t^2)) x)
    (hn : n + -1 ≠ 0) (hd : d ≠ 0) (hp : RealPowerIsDefined (Y x) (n + -1))
    (hΦ : HasDerivAt Φ (Y x ^ (n + -1)) x) (hΨ : HasDerivAt Ψ (Y x ^ (n + -2)) x) :
    HasDerivAt (fun v => b/(d*(n + -1)) * Y v ^ (n + -1) +
      (2*a*Φ v - (a^2+b^2)*Ψ v)) (Y x ^ n) x := by
  have hD := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := Y) hp h
  have hz := hp.ne_zero
  have shift (k : ℤ) : Y x ^ (n + (k : ℝ)) = Y x ^ n * Y x ^ k :=
    PowerDerivativeLaws.real.pow_add_int _ n k hz
  refine ((hD.const_mul (b/(d*(n + -1)))).fun_add ((hΦ.const_mul (2*a)).fun_sub
    (hΨ.const_mul (a^2+b^2)))).congr_deriv ?_
  simp only [PowerExtension.real, show (-1 : ℝ) = ↑(-1 : ℤ) by norm_num,
    show (-2 : ℝ) = ↑(-2 : ℤ) by norm_num, shift, zpow_neg, zpow_one, zpow_ofNat]
  rw [← show (-1 : ℝ) = ↑(-1 : ℤ) by norm_num, hY]
  rw [hY] at hz
  field_simp [hd, hn, hz]
  ring

private theorem upper {Y : ℝ → ℝ} {a b d n t x : ℝ} {Φ Ψ : ℝ → ℝ}
    (hY : Y x = a + b*t) (h : HasDerivAt Y (b * d * (1+t^2)) x)
    (hn : n + 1 ≠ 0) (hd : d ≠ 0) (hp : RealPowerIsDefined (Y x) (n + 1))
    (hΦ : HasDerivAt Φ (Y x ^ (n + 1)) x) (hΨ : HasDerivAt Ψ (Y x ^ (n + 2)) x) :
    HasDerivAt (fun v => (b/(d*(n + 1)) * Y v ^ (n + 1) + (2*a*Φ v - Ψ v)) / (a^2+b^2)) (Y x ^ n) x := by
  have hD := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := Y) hp h
  have hz := hp.ne_zero
  have shift (k : ℤ) : Y x ^ (n + (k : ℝ)) = Y x ^ n * Y x ^ k :=
    PowerDerivativeLaws.real.pow_add_int _ n k hz
  have hΔ : a^2+b^2 ≠ 0 := by
    intro hz'
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact hz (by simp [hY, ha, hb])
  refine (((hD.const_mul (b/(d*(n + 1)))).fun_add ((hΦ.const_mul (2*a)).fun_sub hΨ)).div_const _).congr_deriv ?_
  simp only [PowerExtension.real, show (1 : ℝ) = ↑(1 : ℤ) by norm_num,
    show (2 : ℝ) = ↑(2 : ℤ) by norm_num, shift, zpow_one, zpow_ofNat]
  rw [← show (1 : ℝ) = ↑(1 : ℤ) by norm_num, hY]
  rw [hY] at hz
  field_simp [hd, hn, hz, hΔ]
  ring

open Lean.Parser.Tactic in
macro "read_ratio_recurrence" loc:(location)? : tactic =>
  `(tactic| simp [chart, p, v, order, u, z, Δ, signedSlope, RealTrigRatioRecurrence.add, RealTrigRatioRecurrence.mul,
    RealTrigRatioRecurrence.sub, RealTrigRatioRecurrence.div, RealTrigRatioRecurrence.sq, RealTrigRatioRecurrence.a,
    RealTrigRatioRecurrence.b, RealTrigRatioRecurrence.d, RealTrigRatioRecurrence.m, RealTrigRatioRecurrence.n,
    ConditionHoldsWithPowers, assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two, intValue_real_two, intValue_real_neg_one] $[$loc]?)

set_option hygiene false in
macro "finish_ratio_recurrence" : tactic => `(tactic| (
    have hr := H'.mono fun _ h => h.1
    have hshift (k : ℤ) : ∀ᶠ v in 𝓝 x, RealPowerIsDefined (Y v) (n + (k : ℝ)) :=
      hr.mono fun _ hp => PowerDerivativeLaws.real.defined_add_int k hp
    have hp1 := hshift 1
    have hp2 := hshift 2
    have hm1 := hshift (-1)
    have hm2 := hshift (-2)
    simp only [Int.cast_neg, Int.cast_one, Int.cast_ofNat] at hp1 hp2 hm1 hm2
    have hΔ : a^2 + b^2 ≠ 0 := by
      intro hz
      have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have h := hr.self_of_nhds.ne_zero
      exact h (by dsimp [Y]; simp [ha, hb])
    dsimp [Y, T] at hp1 hp2 hm1 hm2
    refine ⟨?_, fun Φ hΦ hΨ => ⟨?_, ?_⟩⟩
    · simp [H, hp1, hp2, hm1, hm2]
    · simp [H, hp1, hm1, hd, hn, hΔ, add_comm]
    · rw [← H'.self_of_nhds.2]
      first
      | exact lower (Y := Y) (x := x) rfl dY hn hd hm1.self_of_nhds hΦ hΨ
      | simpa only [add_comm (b ^ 2), neg_mul] using lower (Y := Y) (x := x) (a := b) (b := a) (t := T x) rfl dY hn (neg_ne_zero.mpr hd) hm1.self_of_nhds hΦ hΨ
      | exact upper (Y := Y) (x := x) rfl dY hn hd hp1.self_of_nhds hΦ hΨ
      | simpa only [add_comm (b ^ 2), neg_mul] using upper (Y := Y) (x := x) (a := b) (b := a) (t := T x) rfl dY hn (neg_ne_zero.mpr hd) hp1.self_of_nhds hΦ hΨ
  ))

private theorem holds (E : HeadInterpretation ℝ) (rule : CalculusRule) (cot raiseOrder : Bool) :
    (chart rule cot raiseOrder).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart rule cot raiseOrder).body := by
  cases cot <;> cases raiseOrder <;> (intro env hc x hF; read_ratio_recurrence at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
    obtain ⟨hm, hd, hn⟩ := hc
    have em : m = -n := by linarith
    subst m
    have H := hF.1.mono fun _ hv => hv.ne_zero
  case false.false | false.true =>
    let T v := Real.tan (c + d*v)
    let Y v := a + b*T v
    have Q (v : ℝ) (hv : Real.cos (c+d*v) ≠ 0) :
        (a * Real.cos (c+d*v) + b * Real.sin (c+d*v)) / Real.cos (c+d*v) = Y v := by
      dsimp [Y, T]; rw [Real.tan_eq_sin_div_cos]; field_simp
    have H' := (H.and (hF.2.and hF.1)).mono fun v ⟨hv, hU, hS⟩ =>
      Q v hv ▸ RealRationalTrigRatio.ratio_power hU hS
    have dT := ((TrigStrictDerivativeLaws.realWithHeads E).hasStrictDerivAt_tan_linear
      (TrigAndExpLaws.realWithHeads E) H.self_of_nhds).hasDerivAt
    have dY : HasDerivAt Y (b*d*(1+T x^2)) x :=
      (dT.const_mul b |>.const_add a).congr_deriv (by simp only [T, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]; ring)
    finish_ratio_recurrence
  case true.false | true.true =>
    let T v := Real.cot (c + d*v)
    let Y v := b + a*T v
    have Q (v : ℝ) (hv : Real.sin (c+d*v) ≠ 0) :
        (a * Real.cos (c+d*v) + b * Real.sin (c+d*v)) / Real.sin (c+d*v) = Y v := by
      dsimp [Y, T]; rw [Real.cot_eq_cos_div_sin]; field_simp; ring
    have H' := (H.and (hF.2.and hF.1)).mono fun v ⟨hv, hU, hS⟩ =>
      Q v hv ▸ RealRationalTrigRatio.ratio_power hU hS
    have dT := ((TrigStrictDerivativeLaws.realWithHeads E).hasStrictDerivAt_cot_linear
      (TrigAndExpLaws.realWithHeads E) H.self_of_nhds).hasDerivAt
    have dY : HasDerivAt Y (a*(-d)*(1+T x^2)) x :=
      (dT.const_mul a |>.const_add b).congr_deriv (by simp only [T, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]; ring)
    finish_ratio_recurrence

end RealTrigRatioRecurrence

/-- Keep the full quadratic when shifting the real ratio exponent. -/
def rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic : CalculusRule :=
  { RealTrigRatioRecurrence.chart rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction true false with
    id := "integration.rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic" }

def rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.heads : List HeadSemantics := []

theorem rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic_holds_real :
    rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.HoldsForAllExponentsWithHeads rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.heads .real :=
  ⟨by simp [rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.heads, AllHeadsHaveMeaning],
    fun E _ => RealTrigRatioRecurrence.holds E rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReduction true false⟩

/-- Both bases are one and the derivative of the ratio base is nonzero. -/
private theorem ratio_recurrence_instance_9 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic
    let env : String → ℝ := fun v => if v = "c" then Real.pi / 2 else if v = "x" then 0
      else if v = "n" then 3 else if v = "m" then -3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_05Rule009SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic]
  read_ratio_recurrence
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Keep the full quadratic when shifting the real ratio exponent. -/
def rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic : CalculusRule :=
  { RealTrigRatioRecurrence.chart rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction false false with
    id := "integration.rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic" }

def rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.heads : List HeadSemantics := []

theorem rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic_holds_real :
    rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.HoldsForAllExponentsWithHeads rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.heads .real :=
  ⟨by simp [rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.heads, AllHeadsHaveMeaning],
    fun E _ => RealTrigRatioRecurrence.holds E rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReduction false false⟩

/-- Both bases are one and the derivative of the ratio base is nonzero. -/
private theorem ratio_recurrence_instance_10 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic
    let env : String → ℝ := fun v => if v = "c" then 0 else if v = "x" then 0
      else if v = "n" then 3 else if v = "m" then -3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_05Rule010CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic]
  read_ratio_recurrence
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Keep the full quadratic when shifting the real ratio exponent. -/
def rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic : CalculusRule :=
  { RealTrigRatioRecurrence.chart rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction true true with
    id := "integration.rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic" }

def rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.heads : List HeadSemantics := []

theorem rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic_holds_real :
    rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.HoldsForAllExponentsWithHeads rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.heads .real :=
  ⟨by simp [rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.heads, AllHeadsHaveMeaning],
    fun E _ => RealTrigRatioRecurrence.holds E rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReduction true true⟩

/-- Both bases are one and the derivative of the ratio base is nonzero. -/
private theorem ratio_recurrence_instance_11 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic
    let env : String → ℝ := fun v => if v = "c" then Real.pi / 2 else if v = "x" then 0
      else if v = "n" then -3 else if v = "m" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_05Rule011SinPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic]
  read_ratio_recurrence
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- Keep the full quadratic when shifting the real ratio exponent. -/
def rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic : CalculusRule :=
  { RealTrigRatioRecurrence.chart rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction false true with
    id := "integration.rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic" }

def rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.heads : List HeadSemantics := []

theorem rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic_holds_real :
    rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.HoldsForAllExponentsWithHeads rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.heads .real :=
  ⟨by simp [rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic.heads, AllHeadsHaveMeaning],
    fun E _ => RealTrigRatioRecurrence.holds E rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReduction false true⟩

/-- Both bases are one and the derivative of the ratio base is nonzero. -/
private theorem ratio_recurrence_instance_12 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic
    let env : String → ℝ := fun v => if v = "c" then 0 else if v = "x" then 0
      else if v = "n" then -3 else if v = "m" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_05Rule012CosPowerTimesPowerOfLinearInCosAndSinReductionRealQuadratic]
  read_ratio_recurrence
  norm_num [RealPowerIsDefined, Real.sin_pi_div_two, Real.cos_pi_div_two]

end OSR.Rubi
