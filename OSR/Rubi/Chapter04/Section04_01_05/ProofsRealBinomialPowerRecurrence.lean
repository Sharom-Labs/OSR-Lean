module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.StatedRules001To043
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.Toolkit

@[expose] public section
noncomputable section

/-! # Real two-term reduction for a power of a sine–cosine binomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealSineBinomialPower

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def sub := Expr.app2 .sub
def div := Expr.app2 .div
def sq (v : Expr) := Expr.pow v (.int 2)
def n := Expr.var "n"
def a := Expr.var "a"
def b := Expr.var "b"
def d := Expr.var "d"
def z := add (.var "c") (mul d (.var "x"))
def u := add (mul a (.app1 .cos z)) (mul b (.app1 .sin z))
def h := sub (mul a (.app1 .sin z)) (mul b (.app1 .cos z))
def amp := add (sq a) (sq b)

def rule : CalculusRule :=
  { rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedForm with
    id := "integration.rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormRealRecurrence"
    shape := .antiderivRec
    x := "x"
    body := .pow u n
    result := add (div (mul h (.pow u (sub n (.int 1)))) (mul d n))
      (mul (div (mul amp (sub n (.int 1))) n) (.var "I1"))
    integrals := [("I1", .pow u (sub n (.int 2)))]
    description := "Real sine–cosine binomial recurrence retaining the squared amplitude"
    conditions := [.ne d (.int 0), .ne n (.int 0)] }

open Lean.Parser.Tactic in
macro "read_binomial_power" loc:(location)? : tactic =>
  `(tactic| simp [rule, u, RealSineBinomialPower.h, z, amp, RealSineBinomialPower.mul, RealSineBinomialPower.add,
    RealSineBinomialPower.sub, RealSineBinomialPower.div, RealSineBinomialPower.sq, RealSineBinomialPower.a,
    RealSineBinomialPower.b, RealSineBinomialPower.d, RealSineBinomialPower.n, ConditionHoldsWithPowers,
    assignmentWithIntegralValues, DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, intValue_real_two, pow_defined_iff_real, realWithHeads_pow,
    Real.rpow_two] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) :
    rule.HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) rule.body := by
  intro env hc x hF
  read_binomial_power at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hd, hn⟩ := hc
  let U v := a * Real.cos (c + d * v) + b * Real.sin (c + d * v)
  let V v := a * Real.sin (c + d * v) - b * Real.cos (c + d * v)
  have hz := ((hasDerivAt_id' x).const_mul d).const_add c
  have du : HasDerivAt U (-(d * V x)) x :=
    ((hz.cos.const_mul a).fun_add (hz.sin.const_mul b)).congr_deriv (by dsimp [V]; ring)
  have dv : HasDerivAt V (d * U x) x :=
    ((hz.sin.const_mul a).fun_sub (hz.cos.const_mul b)).congr_deriv (by dsimp [U]; ring)
  have h0 := hF.self_of_nhds.ne_zero
  have h1 : ∀ᶠ v in 𝓝 x, RealPowerIsDefined (U v) (n - 1) := hF.mono fun _ hv => by simpa [sub_eq_add_neg] using hv.sub_int 1
  have h2 : ∀ᶠ v in 𝓝 x, RealPowerIsDefined (U v) (n - 2) := hF.mono fun _ hv => by simpa [sub_eq_add_neg] using hv.sub_int 2
  have hp := PowerDerivativeLaws.real.hasDerivAt_comp_div (f := U) h1.self_of_nhds du
  refine ⟨h2, fun Φ hΦ => ⟨by simpa [hd, hn] using h1, ?_⟩⟩
  have ha : U x ^ 2 + V x ^ 2 = a ^ 2 + b ^ 2 := by
    dsimp [U, V]
    linear_combination (a ^ 2 + b ^ 2) * Real.sin_sq_add_cos_sq (c + d * x)
  have eq1 : U x ^ (n - 1) = U x ^ n * (U x)⁻¹ := by
    simpa [sub_eq_add_neg, PowerExtension.real] using PowerDerivativeLaws.real.pow_add_int (U x) n (-1) h0
  have eq2 : U x ^ (n - 2) = U x ^ n * (U x ^ 2)⁻¹ := by
    simpa [sub_eq_add_neg, PowerExtension.real, zpow_neg] using PowerDerivativeLaws.real.pow_add_int (U x) n (-2) h0
  have H := ((dv.fun_mul hp).div_const (d * n)).fun_add (hΦ.const_mul ((a ^ 2 + b ^ 2) * (n - 1) / n))
  refine H.congr_deriv ?_
  change (d * U x * U x ^ (n - 1) + V x * ((n - 1) * U x ^ (n - 1) * -(d * V x) / U x)) / (d * n) +
    ((a ^ 2 + b ^ 2) * (n - 1) / n) * U x ^ (n - 2) = U x ^ n
  rw [eq1, eq2, ← ha]
  field_simp [hd, hn, show U x ≠ 0 from h0]
  ring

end RealSineBinomialPower

def rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormRealRecurrence : CalculusRule := RealSineBinomialPower.rule

def rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormRealRecurrence.heads : List HeadSemantics := []

theorem rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormRealRecurrence_holds_real :
    rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormRealRecurrence.HoldsForAllExponentsWithHeads
      rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormRealRecurrence.heads .real :=
  ⟨by simp [rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormRealRecurrence.heads, AllHeadsHaveMeaning],
    fun E _ => RealSineBinomialPower.holds E⟩

/-- `a=b=d=1, c=x=0, n=3`: the integrand is defined and has derivative `3`. -/
private theorem sine_binomial_power_instance :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormRealRecurrence
    let env : String → ℝ := fun v => if v = "c" ∨ v = "x" then 0 else if v = "n" then 3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_05Rule001PowerOfLinearInCosAndSinClosedFormRealRecurrence]
  read_binomial_power
  norm_num [RealPowerIsDefined]

end OSR.Rubi
