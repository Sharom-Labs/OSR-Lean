module

public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.Toolkit

@[expose] public section
noncomputable section

/-! # Combining the common exponent of two opposite affine factors -/

namespace OSR.Toolkit.RealPairedAffinePowers
open OSR OSR.Calculus OSR.FractionalPower Filter
open scoped Topology

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def sub := Expr.app2 .sub
def sq (u : Expr) := Expr.pow u (.int 2)
def x := Expr.var "x"
def u := add (.var "d") (mul (.var "e") x)
def v := add (.var "f") (mul (.var "g") x)
def p := Expr.var "p"
def q := Expr.var "q"
def quadratic := mul (mul (.var "d") (.var "f")) (sub (.int 1) (sq (mul (.var "c") x)))
def angle := Expr.pow (add (.var "a") (mul (.var "b") (.app1 .arcsinh (mul (.var "c") x)))) (.var "n")
def monomial := Expr.pow (mul (.var "h") x) (.var "m")
def source (weighted : Bool) := mul (mul (if weighted then mul monomial (.pow u p) else .pow u p) (.pow v q)) angle
def target (weighted : Bool) :=
  let A := Expr.pow u (sub p q)
  mul (mul (if weighted then mul monomial A else A) (.pow quadratic q)) angle

def chart (r : CalculusRule) (weighted : Bool) : CalculusRule :=
  { r with
    body := source weighted
    result := .var "I1"
    integrals := [("I1", target weighted)]
    offCutComplex := []
    description := "Combine the common power of the two real affine factors before rewriting their product"
    conditions := [
      .eq (add (mul (.var "e") (.var "f")) (mul (.var "d") (.var "g"))) (.int 0),
      .eq (add (mul (.var "e") (.var "g")) (mul (mul (.var "d") (.var "f")) (sq (.var "c")))) (.int 0),
      .int (sub p q)] }

private theorem pair {u v p q : ℝ} (hu : RealPowerIsDefined u p) (hv : RealPowerIsDefined v q)
    (hi : ∃ z : ℤ, p-q = z) :
    RealPowerIsDefined u (p-q) ∧ RealPowerIsDefined (u*v) q ∧
      u ^ p * v ^ q = u ^ (p-q) * (u*v) ^ q := by
  obtain ⟨j,hj⟩ := hi
  have huj : RealPowerIsDefined u (p-q) := Or.inr ⟨hu.ne_zero,j,hj⟩
  have huq : RealPowerIsDefined u q := by
    have hd := PowerDerivativeLaws.real.defined_of_eq_add_int (-j) hu (show q = p + (↑(-j : ℤ) : ℝ) by push_cast; linarith)
    exact hd
  have hm : RealPowerIsDefined (u*v) q ∧ (u*v)^q = u^q*v^q := by
    by_cases hq : ∃ k : ℤ, q = k
    · obtain ⟨k,rfl⟩ := hq
      exact ⟨Or.inr ⟨mul_ne_zero hu.ne_zero hv.ne_zero,k,rfl⟩, by simp [Real.rpow_intCast,mul_zpow]⟩
    · exact ⟨Or.inl (mul_pos (huq.pos hq) (hv.pos hq)), Real.mul_rpow (huq.pos hq).le (hv.pos hq).le⟩
  refine ⟨huj,hm.1,?_⟩
  conv_lhs => rw [show p = (p-q)+q by ring, huj.add huq]
  rw [hm.2,mul_assoc]

open Lean.Parser.Tactic in
macro "read_real_paired_affine_powers" loc:(location)? : tactic =>
  `(tactic| simp [chart, source, target, x, u, v, p, q, quadratic, angle, monomial, sq,
      RealPairedAffinePowers.mul, RealPairedAffinePowers.add, RealPairedAffinePowers.sub,
      DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers, assignmentWithIntegralValues, Function.update,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, pow_defined_iff_real, realWithHeads_pow,
      Real.rpow_two, intValue_real_two] $[$loc]?)

set_option hygiene false in
macro "finish_real_paired_affine_powers" : tactic => `(tactic| (
  have h₁ := hc (.eq (add (mul (.var "e") (.var "f")) (mul (.var "d") (.var "g"))) (.int 0)) (by simp)
  have h₂ := hc (.eq (add (mul (.var "e") (.var "g")) (mul (mul (.var "d") (.var "f")) (sq (.var "c")))) (.int 0)) (by simp)
  have h₃ := hc (.int (sub p q)) (by simp)
  read_real_paired_affine_powers at h₁ h₂ h₃
  have he (t : ℝ) : (env "d"+env "e"*t)*(env "f"+env "g"*t) = env "d"*env "f"*(1-(env "c"*t)^2) := by
    linear_combination t*h₁+t^2*h₂
  have hU : ∀ᶠ t in 𝓝 t, RealPowerIsDefined (env "d"+env "e"*t) (env "p") := by tauto
  have hV : ∀ᶠ t in 𝓝 t, RealPowerIsDefined (env "f"+env "g"*t) (env "q") := by tauto
  have h := (hU.and hV).mono fun w hw => pair hw.1 hw.2 (h₃.imp fun _ hh => (intValue?_eq_some_iff _ _).1 hh)
  simp only [he] at h
  have hp := h.mono fun _ hh => hh.1
  have hq := h.mono fun _ hh => hh.2.1
  refine ⟨by tauto, fun Φ hI => hI.congr_deriv ?_⟩
  have eqn := h.self_of_nhds.2.2
  simp only [mul_assoc] at eqn ⊢
  rw [← mul_assoc _ _ (_ ^ env "n"), ← eqn]
  simp [mul_assoc]
  ))

theorem holds (E : HeadInterpretation ℝ) (r : CalculusRule) (weighted : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") :
    (chart r weighted).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r weighted).body := by
  simp only [CalculusRule.HoldsForIntegrandWithPowers, chart, hs, hx]
  cases weighted <;> intro env hc t hF <;> read_real_paired_affine_powers at hF ⊢
  all_goals finish_real_paired_affine_powers

end OSR.Toolkit.RealPairedAffinePowers
