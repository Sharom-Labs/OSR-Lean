module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers

@[expose] public section
noncomputable section

/-! # Elementary closed forms for the squared phase projection and its reciprocal -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealSecantElementary

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def sq (u : Expr) := Expr.pow u (.int 2)
def inv (u : Expr) := Expr.pow u (.int (-1))
def angle := add (.var "e") (mul (.var "f") (.var "x"))
def cosProjection := add (mul (.var "a") (.app1 .cos angle)) (mul (.var "b") (.app1 .sin angle))
def sinProjection : Expr := .app2 .sub (mul (.var "a") (.app1 .sin angle)) (mul (.var "b") (.app1 .cos angle))
def amplitudeSq := add (sq (.var "a")) (sq (.var "b"))

def elementary (r : CalculusRule) (reciprocal : Bool) : CalculusRule :=
  let dsq := sq (.var "d")
  let f := Expr.var "f"
  let vm := if reciprocal then 2 else -2
  { r with
    shape := .antideriv
    x := "x"
    body := mul (.pow (mul (.var "d") (.app1 .sec angle)) (.var "m"))
      (.pow (add (.var "a") (mul (.var "b") (.app1 .tan angle))) (.var "n"))
    conditions := [.eq (.var "m") (.int vm), .eq (.var "n") (.int (-vm)), .ne f (.int 0)]
    result := if reciprocal then mul (mul dsq (inv (mul f amplitudeSq))) (mul sinProjection (inv cosProjection))
      else mul (inv (mul (.int 2) dsq)) (add (mul amplitudeSq (.var "x"))
        (mul (mul cosProjection sinProjection) (inv f)))
    excluded := [], offCutReal := [], offCutComplex := [], integrals := []
    description := "Closed real antiderivative using the sine and cosine phase projections" }

end RealSecantElementary

open RealSecantElementary

open Lean.Parser.Tactic in
local macro "read_phase" loc:(location)? : tactic =>
  `(tactic| simp [elementary, RealSecantElementary.add, RealSecantElementary.mul, RealSecantElementary.sq,
    RealSecantElementary.inv, cosProjection, sinProjection, amplitudeSq, angle, ConditionHoldsWithPowers,
    evalWithPowers, DefinedWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow,
    intValue_real_two, intValue_real_neg_one, Real.rpow_two, Real.rpow_neg_one] $[$loc]?)

private theorem phase_projections {a b e f t : ℝ} :
    let A := fun v => a * Real.cos (e + f * v) + b * Real.sin (e + f * v)
    let B := fun v => a * Real.sin (e + f * v) - b * Real.cos (e + f * v)
    HasDerivAt A (-f * B t) t ∧ HasDerivAt B (f * A t) t ∧ A t ^ 2 + B t ^ 2 = a ^ 2 + b ^ 2 := by
  intro A B
  have h := ((hasDerivAt_id' t).const_mul f).const_add e
  have hs := h.sin
  have hc := h.cos
  refine ⟨((hc.const_mul a).fun_add (hs.const_mul b)).congr_deriv ?_,
    ((hs.const_mul a).fun_sub (hc.const_mul b)).congr_deriv ?_, ?_⟩
  · dsimp [B]; ring
  · dsimp [A]; ring
  · dsimp [A, B]
    linear_combination (a^2 + b^2) * Real.sin_sq_add_cos_sq (e + f * t)

private theorem elementary_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (reciprocal : Bool) :
    (elementary r reciprocal).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (elementary r reciprocal).body := by
  cases reciprocal <;> (intro env hc x hF; read_phase at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
    obtain ⟨hm, hn, hf⟩ := hc
    rw [hm, hn] at hF ⊢
    simp only [Real.rpow_two, Real.rpow_neg_ofNat, zpow_neg, zpow_natCast] at ⊢
    have hC := hF.1.1.self_of_nhds
    have hd := left_ne_zero_of_mul hF.1.2.self_of_nhds.ne_zero
    obtain ⟨hA, hB, hS⟩ := phase_projections (a := a) (b := b) (e := e) (f := f) (t := x)
    let A := fun v => a * Real.cos (e + f * v) + b * Real.sin (e + f * v)
    let B := fun v => a * Real.sin (e + f * v) - b * Real.cos (e + f * v)
    change A x ^ 2 + B x ^ 2 = a ^ 2 + b ^ 2 at hS
    have hU {v : ℝ} (h : Real.cos (e + f * v) ≠ 0) :
        a + b * Real.tan (e + f * v) = A v / Real.cos (e + f * v) := by
      dsimp [A]
      rw [Real.tan_eq_sin_div_cos]
      field_simp
  · refine ⟨⟨Or.inl hd, Or.inl hf⟩, ?_⟩
    have h0 := (hasDerivAt_id' x).const_mul (a ^ 2 + b ^ 2)
    have ht := ((hA.fun_mul hB).mul_const f⁻¹)
    refine ((h0.fun_add ht).const_mul ((d ^ 2)⁻¹ * 2⁻¹)).congr_deriv ?_
    simp only [mul_one]
    change (d ^ 2)⁻¹ * 2⁻¹ *
      (a ^ 2 + b ^ 2 + (-f * B x * B x + A x * (f * A x)) * f⁻¹) = _
    rw [← hS, hU hC, RealFunctions.sec]
    field_simp [hf, hd, hC]
    ring
  · have hAne : ∀ᶠ v in 𝓝 x, A v ≠ 0 := by
      filter_upwards [hF.2.1, hF.2.2] with v h1 h2
      exact (div_ne_zero_iff.mp (hU h1 ▸ h2.ne_zero)).1
    have hAZ := hAne.self_of_nhds
    have hAmp : a ^ 2 + b ^ 2 ≠ 0 := by
      rw [← hS]
      exact ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hAZ) (sq_nonneg _))
    refine ⟨⟨Or.inl ⟨hf, hAmp⟩, hAne.mono fun _ h => Or.inl h⟩, ?_⟩
    have hQ := hB.div hA hAZ
    have hD := (hQ.const_mul (d ^ 2 * ((a ^ 2 + b ^ 2)⁻¹ * f⁻¹)))
    simp only [div_eq_mul_inv] at hD
    refine hD.congr_deriv ?_
    change d ^ 2 * ((a ^ 2 + b ^ 2)⁻¹ * f⁻¹) *
      ((f * A x * A x - B x * (-f * B x)) * (A x ^ 2)⁻¹) = _
    rw [show f * A x * A x - B x * (-f * B x) = f * (a ^ 2 + b ^ 2) by
      rw [← hS]
      ring]
    rw [hU hC, RealFunctions.sec]
    field_simp [hf, hAmp, hAZ, hC]

/-- Closed form in the sine and cosine phase projections for the indicated square exponent. -/
def rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection : CalculusRule :=
  { elementary rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm true with
    id := "integration.rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection" }

def rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection_holds_real :
    rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact elementary_holds E rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedForm true

private theorem real_instance_3 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection
    let s : String → ℝ := fun s =>
      if s = "e" then -1 else if s = "m" then 2 else if s = "n" then -2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_02Rule003SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection]
  read_phase
  norm_num [RealFunctions.sec, RealPowerIsDefined]

/-- Closed form in the sine and cosine phase projections for the indicated square exponent. -/
def rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection : CalculusRule :=
  { elementary rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm false with
    id := "integration.rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection" }

def rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection_holds_real :
    rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact elementary_holds E rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedForm false

private theorem real_instance_8 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection
    let s : String → ℝ := fun s =>
      if s = "e" then -1 else if s = "m" then -2 else if s = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_02Rule008SecPowerTimesPowerOfLinearInTanClosedFormRealPhaseProjection]
  read_phase
  norm_num [RealFunctions.sec, RealPowerIsDefined]

end OSR.Rubi
