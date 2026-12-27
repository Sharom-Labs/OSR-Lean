module

public import OSR.Toolkit.RealReciprocalTrigFactors
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns

/-! # Combine real sine and tangent powers without sign guards. -/

@[expose] public section
noncomputable section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The two signed powers in the original sine–tangent product. -/
def sineTangentFactor : Expr :=
  .app2 .mul (.pow (.app2 .mul (.var "a") (nestedTrigBase .sin)) (.var "m"))
    (.pow (.app2 .mul (.var "b") (nestedTrigBase .tan)) (.var "n"))

/-- The combined power of absolute sine divided by the power of absolute cosine. -/
def sineTangentMagnitude : Expr :=
  .app2 .div (.pow (.app1 .abs (nestedTrigBase .sin)) (.app2 .add (.var "m") (.var "n")))
    (absoluteParameterPower (nestedTrigBase .cos) "n")

theorem sine_tangent_factor_replacement : RealPowerFactorReplacement sineTangentFactor sineTangentMagnitude := by
  intro env t
  dsimp only
  simp only [sineTangentFactor,sineTangentMagnitude,absoluteParameterPower,nestedTrigBase,DefinedWithPowers,
    evalWithPowers,Expr.closed,Bool.and_false,Bool.false_eq_true,false_and,false_or,true_and,and_true,
    Function.update_self, Toolkit.real_interpretation_abs_eq, Toolkit.real_abs_defined, Toolkit.real_pow_eq,
    Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_of_ne (by decide : "f" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x")]
  let z (v : ℝ) := env "e" + env "f" * v
  let X (v : ℝ) := env "a" * Real.sin (z v)
  let Y (v : ℝ) := env "b" * Real.tan (z v)
  let H (v : ℝ) := |Real.sin (z v)| ^ (env "m" + env "n") / |Real.cos (z v)| ^ env "n"
  rintro ⟨hx, hc, hy⟩
  change Real.cos (z t) ≠ 0 at hc
  have hz : ContinuousAt z t := (continuousAt_id.const_mul _).const_add _
  have hS : ContinuousAt (Real.sin ∘ z) t := Real.continuous_sin.continuousAt.comp hz
  have hC : ContinuousAt (Real.cos ∘ z) t := Real.continuous_cos.continuousAt.comp hz
  have hT := ContinuousAt.comp (f := z) (x := t) (Real.continuousAt_tan.2 hc) hz
  have hs : Real.sin (z t) ≠ 0 := right_ne_zero_of_mul (ne_zero_of_rpow_defined ((real_pow_defined_iff _ _).1 hx))
  obtain ⟨K, hK⟩ := eventually_rpow_eq_const_mul_abs_rpow (show ContinuousAt X t from hS.const_mul _)
    ((real_pow_defined_iff _ _).1 hx)
  obtain ⟨L, hL⟩ := eventually_rpow_eq_const_mul_abs_rpow (show ContinuousAt Y t from hT.const_mul _)
    ((real_pow_defined_iff _ _).1 hy)
  refine ⟨(K * |env "a"| ^ env "m") * (L * |env "b"| ^ env "n"), ?_⟩
  filter_upwards [hS.eventually_ne hs,hC.eventually_ne hc,hK,hL] with v hs hc ⟨_,hx⟩ ⟨_,hy⟩ _
  have hsP : 0 < |Real.sin (z v)| := abs_pos.2 hs
  have hcP : 0 < |Real.cos (z v)| := abs_pos.2 hc
  have hcR := Real.rpow_pos_of_pos hcP (env "n")
  refine ⟨⟨(real_pow_defined_iff _ _).2 (.inl hsP),(real_pow_defined_iff _ _).2 (.inl hcP),hcR.ne'⟩,
    div_pos (Real.rpow_pos_of_pos hsP _) hcR, ?_⟩
  change X v ^ env "m" * Y v ^ env "n" = _ * H v
  rw [hx, hy]
  simp only [X,Y,H,Real.tan_eq_sin_div_cos,abs_mul,abs_div]
  rw [Real.mul_rpow (abs_nonneg _) hsP.le, Real.mul_rpow (abs_nonneg _) (div_nonneg hsP.le hcP.le),
    Real.div_rpow hsP.le hcP.le, Real.rpow_add hsP]
  ring

end OSR.Toolkit
