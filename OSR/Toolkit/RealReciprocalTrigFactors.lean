module

public import OSR.Toolkit.RealNestedPowerReduction
public import OSR.Toolkit.RealPowerFactorReplacement
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns

/-! # Remove a scale or a reciprocal trigonometric function from a real power. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The phase with the names used by the source. -/
def reciprocalTrigPhase (e f : String) : Expr := .app2 .add (.var e) (.app2 .mul (.var f) (.var "x"))

/-- Absolute value raised to a parameter power. -/
def absoluteParameterPower (B : Expr) (p : String) : Expr := .pow (.app1 .abs B) (.var p)

/-- The reciprocal of an expression, written without an integer power. -/
def reciprocalTrigFactor (B : Expr) : Expr := .app2 .div (.int 1) B

theorem scaled_sine_factor_replacement (d p : String) (hd : d ≠ "x") (hp : p ≠ "x") :
    RealPowerFactorReplacement (.pow (.app2 .mul (.var d) (nestedTrigBase .sin)) (.var p))
      (absoluteParameterPower (nestedTrigBase .sin) p) := by
  refine real_power_factor_replacement _ _ p hp ?_
  intro env t
  dsimp only
  intro _ ht
  let z (v : ℝ) := env "e" + env "f" * v
  have hz : ContinuousAt z t := (continuousAt_id.const_mul _).const_add _
  simp only [nestedTrigBase,evalWithPowers, Function.update_self, Function.update_of_ne hd,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"),
    Toolkit.real_interpretation_abs_eq, Toolkit.real_abs_defined, DefinedWithPowers, true_and, and_true] at ht ⊢
  change ContinuousAt (fun v => env d * (Real.sin ∘ z) v) t ∧ _
  refine ⟨(Real.continuous_sin.continuousAt.comp hz).const_mul _, |env d|, ?_, ?_⟩
  · exact abs_pos.2 (fun h => (ne_zero_of_rpow_defined ((real_pow_defined_iff _ _).1 ht)) (by rw [h,zero_mul]))
  · exact .of_forall fun _ _ => abs_mul _ _

theorem scaled_secant_factor_replacement (g p : String) (hg : g ≠ "x") (hp : p ≠ "x") :
    RealPowerFactorReplacement (.pow (.app2 .mul (.var g) (nestedTrigBase .sec)) (.var p))
      (.pow (reciprocalTrigFactor (.app1 .abs (nestedTrigBase .cos))) (.var p)) := by
  refine real_power_factor_replacement _ _ p hp ?_
  intro env t
  dsimp only
  intro ht hp
  let z (v : ℝ) := env "e" + env "f" * v
  have hz : ContinuousAt z t := (continuousAt_id.const_mul _).const_add _
  simp only [nestedTrigBase, reciprocalTrigFactor, evalWithPowers, Function.update_self, Function.update_of_ne hg,
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"),
    TrigAndExpLaws.real.sec_eq, Toolkit.real_interpretation_abs_eq, Toolkit.real_abs_defined, DefinedWithPowers, true_and, and_true] at ht hp ⊢
  change ContinuousAt (fun v => env g * ((Real.cos ∘ z) v)⁻¹) t ∧ _
  refine ⟨((Real.continuous_cos.continuousAt.comp hz).inv₀ ht).const_mul _, |env g|, ?_, ?_⟩
  · exact abs_pos.2 (fun h => (ne_zero_of_rpow_defined ((real_pow_defined_iff _ _).1 hp)) (by rw [h,zero_mul]))
  · refine .of_forall fun v hv => ⟨abs_ne_zero.mpr hv, ?_⟩
    rw [abs_mul, abs_inv, Int.cast_one, one_div]

/-- The affine cosecant base and its form without cosecant (with a positive denominator). -/
def affineCosecantSource (e f : String) : Expr :=
  .app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (reciprocalTrigPhase e f)))

def affineCosecantMagnitude (e f : String) : Expr :=
  let s := Expr.app1 .sin (reciprocalTrigPhase e f)
  .app2 .div (.app1 .abs (.app2 .add (.app2 .mul (.var "a") s) (.var "b"))) (.app1 .abs s)

theorem affine_cosecant_factor_replacement (e f p : String) (he : e ≠ "x") (hf : f ≠ "x") (hp : p ≠ "x") :
    RealPowerFactorReplacement (.pow (affineCosecantSource e f) (.var p))
      (.pow (affineCosecantMagnitude e f) (.var p)) := by
  refine real_power_factor_replacement _ _ p hp ?_
  intro env t
  dsimp only
  intro ht _
  let z (v : ℝ) := env e + env f * v
  have hz : ContinuousAt z t := (continuousAt_id.const_mul _).const_add _
  simp only [affineCosecantSource, affineCosecantMagnitude, reciprocalTrigPhase, evalWithPowers,
    Function.update_self, Function.update_of_ne he, Function.update_of_ne hf,
    Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    TrigAndExpLaws.real.csc_eq, Toolkit.real_interpretation_abs_eq, Toolkit.real_abs_defined,
    DefinedWithPowers, true_and, and_true] at ht ⊢
  change ContinuousAt (fun v => env "a" + env "b" * ((Real.sin ∘ z) v)⁻¹) t ∧ _
  refine ⟨(((Real.continuous_sin.continuousAt.comp hz).inv₀ ht).const_mul _).const_add _, 1, one_pos, ?_⟩
  refine .of_forall fun v hv => ⟨abs_ne_zero.mpr hv, ?_⟩
  change |env "a" + env "b" * (Real.sin (z v))⁻¹| = 1 * (|env "a" * Real.sin (z v) + env "b"| / |Real.sin (z v)|)
  rw [one_mul, ← abs_div]
  congr 1
  have hn : Real.sin (z v) ≠ 0 := hv
  field_simp [hn]

end OSR.Toolkit
