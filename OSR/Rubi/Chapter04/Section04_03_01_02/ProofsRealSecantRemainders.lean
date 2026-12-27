module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules011To027
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Reduction of real secant powers with a non-isotropic tangent binomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealSecantRemainder

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def neg := Expr.app1 .neg
def inv (u : Expr) := Expr.pow u (.int (-1))
def sq (u : Expr) := Expr.pow u (.int 2)
def z := add (.var "e") (mul (.var "f") (.var "x"))
def secantBase := mul (.var "d") (.app1 .sec z)
def tangentBase := add (.var "a") (mul (.var "b") (.app1 .tan z))
def delta := add (sq (.var "a")) (sq (.var "b"))
def shifted (m n : ℤ) := mul (.pow secantBase (add (.var "m") (.int m))) (.pow tangentBase (add (.var "n") (.int n)))
def lowerDenominator := add (add (.var "m") (.var "n")) (.int (-1))
def doubleDenominator := add (.var "m") (mul (.int 2) (.var "n"))
def coefficient := mul (sq (.var "d")) (add (.var "m") (.int (-2)))
def body := mul (.pow secantBase (.var "m")) (.pow tangentBase (.var "n"))
def lowered (dn : ℤ) := mul (.pow secantBase (.var "m")) (.pow tangentBase (add (.var "n") (.int dn)))
def core (r : CalculusRule) : CalculusRule :=
  { r with shape := .antiderivRec, x := "x", body := body, excluded := [], offCutReal := [], offCutComplex := [] }
def lower (r : CalculusRule) : CalculusRule :=
  { core r with
    conditions := [.ne (.var "f") (.int 0), .ne lowerDenominator (.int 0)]
    result := mul (inv lowerDenominator) (add
      (add (mul (mul (.var "b") (inv (.var "f"))) (lowered (-1)))
        (mul (mul (.var "a") (add doubleDenominator (.int (-2)))) (.var "I1")))
      (mul (neg (mul (add (.var "n") (.int (-1))) delta)) (.var "I2")))
    integrals := [("I1", lowered (-1)), ("I2", lowered (-2))]
    description := "Lower the tangent power while retaining the non-isotropic remainder" }

def shift (r : CalculusRule) (double : Bool) : CalculusRule :=
  let h := if double then doubleDenominator else lowerDenominator
  let c := if double then .int 2 else .int 1
  let n₁ := if double then 2 else 1
  let a₁ := if double then .int 1 else .var "a"
  { core r with
    conditions := [.ne (.var "f") (.int 0), .ne (.var "b") (.int 0), .ne h (.int 0)]
    result := mul (inv (mul (sq (.var "b")) h)) (add
      (add (mul (mul (mul c (.var "b")) (mul (sq (.var "d")) (inv (.var "f")))) (shifted (-2) 1))
        (mul (neg (mul a₁ coefficient)) (.var "I1")))
      (mul (mul coefficient delta) (.var "I2")))
    integrals := [("I1", shifted (-2) n₁), ("I2", shifted (-2) 0)]
    description := "Lower the secant power while retaining the non-isotropic remainder" }

end RealSecantRemainder

open RealSecantRemainder

open Lean.Parser.Tactic in
local macro "read_secant_remainder" loc:(location)? : tactic =>
  `(tactic| simp [lower, shift, core, RealSecantRemainder.body, RealSecantRemainder.delta, lowered, shifted, coefficient,
    lowerDenominator, doubleDenominator, secantBase, tangentBase, z, RealSecantRemainder.add, RealSecantRemainder.mul, RealSecantRemainder.neg, RealSecantRemainder.inv, RealSecantRemainder.sq,
    ConditionHoldsWithPowers, assignmentWithIntegralValues,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, IsDifferentiableTerm,
    exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, Function.update,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, Real.rpow_two, Real.rpow_neg_one, intValue_real_two, intValue_real_neg_one]
    $[$loc]?)

private theorem domain_shift {u p : ℝ} (h : RealPowerIsDefined u p) (k : ℤ) :
    RealPowerIsDefined u (p + k) := PowerDerivativeLaws.real.defined_add_int k h

private theorem power_shift {u p : ℝ} (h : RealPowerIsDefined u p) (k : ℤ) :
    u ^ (p + k) = u ^ p * u ^ k := PowerDerivativeLaws.real.pow_add_int u p k h.ne_zero

private theorem secant_product_deriv {a b d e f m n t : ℝ}
    (hc : Real.cos (e + f * t) ≠ 0)
    (hv : RealPowerIsDefined (d * RealFunctions.sec (e + f * t)) m)
    (hu : RealPowerIsDefined (a + b * Real.tan (e + f * t)) n) :
    let T := Real.tan (e + f * t)
    let v := d * RealFunctions.sec (e + f * t)
    let u := a + b * T
    HasDerivAt (fun x => (d * RealFunctions.sec (e + f * x)) ^ m *
      (a + b * Real.tan (e + f * x)) ^ n)
      (v ^ m * u ^ n * f * (m * T + n * b * (1 + T ^ 2) * u⁻¹)) t := by
  dsimp only
  have hL : HasDerivAt (fun x => e + f * x) f t := by
    simpa using ((hasDerivAt_id' t).const_mul f).const_add e
  have hV := hasDerivAt_const_mul_sec_comp hL d hc
  have hT := hasDerivAt_real_fieldInterpretation_tan_linear e f t hc
  have hU := (hT.const_mul b).const_add a
  have hVm := PowerDerivativeLaws.real.hasDerivAt_comp_div
    (f := fun x => d * RealFunctions.sec (e + f * x)) hv hV
  have hUn := PowerDerivativeLaws.real.hasDerivAt_comp_div
    (f := fun x => a + b * Real.tan (e + f * x)) hu hU
  refine (hVm.fun_mul hUn).congr_deriv ?_
  simp only [PowerExtension.real, FieldInterpretation.real]
  field_simp [left_ne_zero_of_mul hv.ne_zero, right_ne_zero_of_mul hv.ne_zero, hu.ne_zero]

private theorem lower_holds (E : HeadInterpretation ℝ) (r : CalculusRule) :
    (lower r).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (lower r).body := by
  intro env hc x hF
  read_secant_remainder at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n at *
  have hU₁ : ∀ᶠ y in 𝓝 x, RealPowerIsDefined (a + b * Real.tan (e + f * y)) (n + -1) :=
    hF.2.2.mono fun _ h => by simpa using domain_shift h (-1)
  have hU₂ : ∀ᶠ y in 𝓝 x, RealPowerIsDefined (a + b * Real.tan (e + f * y)) (n + -2) :=
    hF.2.2.mono fun _ h => by simpa using domain_shift h (-2)
  refine ⟨⟨⟨hF.1, hF.2.1, hU₁⟩, hF.1, hF.2.1, hU₂⟩, fun Φ h1 h2 => ?_⟩
  refine ⟨⟨Or.inl hc.2, Or.inl hc.1, hF.1, hF.2.1, hU₁⟩, ?_⟩
  have hp := secant_product_deriv hF.1.1.self_of_nhds hF.1.2.self_of_nhds hU₁.self_of_nhds
  simp only [← neg_mul]
  refine ((((hp.const_mul (b * f⁻¹)).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).const_mul _).congr_deriv ?_
  let T := Real.tan (e + f * x)
  let v := d * RealFunctions.sec (e + f * x)
  let u := a + b * T
  have hu : RealPowerIsDefined u n := hF.2.2.self_of_nhds
  change (m + n + -1)⁻¹ * (b * f⁻¹ * (v ^ m * u ^ (n + -1) * f *
    (m * T + (n + -1) * b * (1 + T ^ 2) * u⁻¹)) +
    a * (m + 2 * n + -2) * (v ^ m * u ^ (n + -1)) +
    -(n + -1) * (a ^ 2 + b ^ 2) * (v ^ m * u ^ (n + -2))) = v ^ m * u ^ n
  rw [show u ^ (n + -1) = u ^ n * u⁻¹ by simpa using power_shift hu (-1),
    show u ^ (n + -2) = u ^ n * (u ^ 2)⁻¹ by simpa using power_shift hu (-2)]
  generalize v ^ m = secantBase₀
  generalize u ^ n = tangentBase₀
  have hu0 := hu.ne_zero
  generalize huEq : u = tangentBase₁ at hu0 ⊢
  field_simp [hc.1, hc.2, hu0]
  rw [← huEq]
  dsimp only [u]
  ring

private theorem shift_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (double : Bool) :
    (shift r double).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (shift r double).body := by
  cases double <;> (intro env hc x hF; read_secant_remainder at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n at *
    have hV : ∀ᶠ y in 𝓝 x, RealPowerIsDefined (d * RealFunctions.sec (e + f * y)) (m + -2) :=
      hF.1.2.mono fun _ h => by simpa using domain_shift h (-2)
    have hU₁ : ∀ᶠ y in 𝓝 x, RealPowerIsDefined (a + b * Real.tan (e + f * y)) (n + 1) :=
      hF.2.2.mono fun _ h => by simpa using domain_shift h 1
    have hU₂ : ∀ᶠ y in 𝓝 x, RealPowerIsDefined (a + b * Real.tan (e + f * y)) (n + 2) :=
      hF.2.2.mono fun _ h => by simpa using domain_shift h 2
    refine ⟨⟨⟨⟨hF.1.1, hV⟩, hF.2.1, ?_⟩, ⟨hF.1.1, hV⟩, hF.2⟩, fun Φ h1 h2 => ?_⟩
    · first | exact hU₁ | exact hU₂
    refine ⟨⟨Or.inl hc.2, Or.inl hc.1, ⟨hF.1.1, hV⟩, hF.2.1, hU₁⟩, ?_⟩
    have hp := secant_product_deriv hF.1.1.self_of_nhds hV.self_of_nhds hU₁.self_of_nhds
    simp only [← neg_mul]
    refine ((((hp.const_mul _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).const_mul _).congr_deriv ?_
    let T := Real.tan (e + f * x)
    let v := d * RealFunctions.sec (e + f * x)
    let u := a + b * T
    have hu : RealPowerIsDefined u n := hF.2.2.self_of_nhds
    have hv : RealPowerIsDefined v (m + -2) := hV.self_of_nhds
    have hvEq : v ^ m = v ^ (m + -2) * v ^ 2 := by
      have h := power_shift hv 2
      norm_num at h ⊢
      simpa only [show m + -2 + 2 = m by ring] using h
    have hsec : v ^ 2 = d ^ 2 * (1 + T ^ 2) := by
      have h := (InterpretationLaws.realWithHeads E).fn.tan_sq_sec (u := e + f * x) hF.1.1.self_of_nhds
      change T ^ 2 = RealFunctions.sec (e + f * x) ^ 2 - 1 at h
      rw [show v ^ 2 = d ^ 2 * RealFunctions.sec (e + f * x) ^ 2 by apply mul_pow]
      rw [show RealFunctions.sec (e + f * x) ^ 2 = T ^ 2 + 1 by linarith]
      ring
    have hn₁ : u ^ (n + 1) = u ^ n * u := by simpa using power_shift hu 1
    have hn₂ : u ^ (n + 2) = u ^ n * u ^ 2 := by simpa using power_shift hu 2
    change _ = v ^ m * u ^ n
    rw [hvEq, hsec]
    dsimp only [v, u, T]
    dsimp only [u, T] at hn₁ hn₂
    simp only [hn₁, hn₂]
    generalize (d * RealFunctions.sec (e + f * x)) ^ (m + -2) = secantBase₀
    generalize (a + b * Real.tan (e + f * x)) ^ n = tangentBase₀
    have hU0 := hu.ne_zero
    change a + b * Real.tan (e + f * x) ≠ 0 at hU0
    generalize hUeq : a + b * Real.tan (e + f * x) = tangentBase₁ at hU0 ⊢
    have hf := hc.1
    have hb := hc.2.1
    have hden := hc.2.2
    field_simp [hf, hb, hden, hU0]
    rw [← hUeq]
    ring

/-- Keep the remainder proportional to `a² + b²`, which does not vanish over ℝ. -/
def rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionRealRemainder : CalculusRule :=
  { lower rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction with
    id := "integration.rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionRealRemainder" }

def rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact lower_holds E rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReduction

/-- Keep the remainder proportional to `a² + b²`, which does not vanish over ℝ. -/
def rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReductionRealRemainder : CalculusRule :=
  { lower rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction with
    id := "integration.rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReductionRealRemainder" }

def rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact lower_holds E rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReduction

/-- Keep the remainder proportional to `a² + b²`, which does not vanish over ℝ. -/
def rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReductionRealRemainder : CalculusRule :=
  { lower rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction with
    id := "integration.rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReductionRealRemainder" }

def rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact lower_holds E rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReduction

/-- Reduce the secant power by two, without assuming the tangent quadratic is a perfect square. -/
def rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionRealRemainder : CalculusRule :=
  { shift rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction false with
    id := "integration.rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionRealRemainder" }

def rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact shift_holds E rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReduction false

/-- Reduce the secant power by two with the double shift in the first residual integral. -/
def rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionRealRemainder : CalculusRule :=
  { shift rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction true with
    id := "integration.rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionRealRemainder" }

def rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionRealRemainder_holds_real :
    rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionRealRemainder.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionRealRemainder.heads], fun E _ => ?_⟩
  exact shift_holds E rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReduction true

private def sample (s : String) : ℝ :=
  if s = "e" then -1 else if s = "m" then 5 / 2 else if s = "n" then 3 / 2 else 1

private theorem secant_instance_9 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionRealRemainder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sample c) ∧
      DefinedWithPowers I P sample r.body := by
  simp only [rubi04_03_01_02Rule009SecPowerTimesPowerOfLinearInTanReductionRealRemainder]
  read_secant_remainder
  norm_num [sample, RealFunctions.sec, RealPowerIsDefined]

private theorem secant_instance_13 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReductionRealRemainder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sample c) ∧
      DefinedWithPowers I P sample r.body := by
  simp only [rubi04_03_01_02Rule013SecPowerTimesPowerOfLinearInTanReductionRealRemainder]
  read_secant_remainder
  norm_num [sample, RealFunctions.sec, RealPowerIsDefined]

private theorem secant_instance_18 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReductionRealRemainder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sample c) ∧
      DefinedWithPowers I P sample r.body := by
  simp only [rubi04_03_01_02Rule018SecPowerTimesPowerOfLinearInTanReductionRealRemainder]
  read_secant_remainder
  norm_num [sample, RealFunctions.sec, RealPowerIsDefined]

private theorem secant_instance_16 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionRealRemainder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sample c) ∧
      DefinedWithPowers I P sample r.body := by
  simp only [rubi04_03_01_02Rule016SecPowerTimesPowerOfLinearInTanReductionRealRemainder]
  read_secant_remainder
  norm_num [sample, RealFunctions.sec, RealPowerIsDefined]

private theorem secant_instance_15 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionRealRemainder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P sample c) ∧
      DefinedWithPowers I P sample r.body := by
  simp only [rubi04_03_01_02Rule015SecPowerTimesPowerOfLinearInTanReductionRealRemainder]
  read_secant_remainder
  norm_num [sample, RealFunctions.sec, RealPowerIsDefined]

end OSR.Rubi
