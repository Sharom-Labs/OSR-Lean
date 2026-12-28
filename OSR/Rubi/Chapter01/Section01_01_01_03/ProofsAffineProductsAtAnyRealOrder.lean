module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules058To081AndUnreleasedRules070To072AndVersion4_16Rules001To004WithPowersOfLinear
import OSR.FractionalPower.Toolkit

@[expose] public noncomputable section

/-! # Combining real powers after cancellation of the linear coefficient

If either affine factor is negative, the common order is already integral by source
admissibility. If both are positive, the usual product law for real powers applies.

For affine factors `A(x) = a+b*x` and `C(x) = c+d*x`, the coefficient condition
`b*c+a*d=0` makes their product the written quadratic `a*c+b*d*x^2`. It does
not impose any separate nonzero condition on the slopes. In particular the
example with two constant factors at order `1/2` is in the real domain.

The argument uses only real definedness. Over the principal complex branch,
two factors off the cut can multiply to a point on the cut or their arguments
can cross the principal angle when added. For example, the factors `i+x` and
`i-x` at real `x` near 1 are both off the cut, while their product `-1-x²`
is a varying negative real base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem mul_real_power_on_source {u v p : ℝ} (hu : PowerExtension.real.powDefined u p)
    (hv : PowerExtension.real.powDefined v p) :
    PowerExtension.real.powDefined (u * v) p ∧ (u * v) ^ p = u ^ p * v ^ p := by
  let K := PowerDerivativeLaws.real
  by_cases hp : ∃ j : ℤ, p = j
  · obtain ⟨j, rfl⟩ := hp
    exact ⟨K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ hu) (K.ne_zero _ _ hv)), by
      rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]⟩
  · have u0 : 0 < u := hu.resolve_right fun h => hp h.2
    have v0 : 0 < v := hv.resolve_right fun h => hp h.2
    exact ⟨.inl (mul_pos u0 v0), Real.mul_rpow u0.le v0.le⟩

/-- Release #001 with no separate integer order restriction. -/
def rubi01_01_01_03Rule001ThreeLinearPowersRewritingAtAnyRealOrder : CalculusRule :=
  { rubi01_01_01_03Rule001ThreeLinearPowersRewriting with
    id := "integration.rubi01_01_01_03Rule001ThreeLinearPowersRewritingAtAnyRealOrder"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:1"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
      .eq (.var "n") (.var "m")] }

theorem rubi01_01_01_03Rule001ThreeLinearPowersRewritingAtAnyRealOrder_holds_real :
    rubi01_01_01_03Rule001ThreeLinearPowersRewritingAtAnyRealOrder.HoldsForAllExponents .real := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule001ThreeLinearPowersRewritingAtAnyRealOrder, rubi01_01_01_03Rule001ThreeLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "m" = m, env "n" = n at *
  simp only [PowerDerivativeLaws.real.pow_two] at *
  obtain ⟨hrel, hNM⟩ := hcs
  subst n
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have factor (x : ℝ) : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination -x * hrel
  have hQ : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (a * c + b * d * x ^ 2) m := by
    filter_upwards [hA, hC] with x h₁ h₂
    rw [factor]
    exact (mul_real_power_on_source h₁ h₂).1
  refine ⟨⟨hQ, hE⟩, fun Φ h => ?_⟩
  have hAt := hA.self_of_nhds
  have hCt := hC.self_of_nhds
  have hmul := (mul_real_power_on_source hAt hCt).2
  rw [factor] at h
  exact h.congr_deriv (congrArg (fun y : ℝ => y * _) hmul)

theorem rubi01_01_01_03Rule001ThreeLinearPowersRewritingAtAnyRealOrder_instance_real :
    let env : String → ℝ := fun s => if s = "b" ∨ s = "d" then 0 else if s = "m" ∨ s = "n" then 1/2 else 1
    (∀ c ∈ rubi01_01_01_03Rule001ThreeLinearPowersRewritingAtAnyRealOrder.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule001ThreeLinearPowersRewritingAtAnyRealOrder.body := by
  norm_num [rubi01_01_01_03Rule001ThreeLinearPowersRewritingAtAnyRealOrder, rubi01_01_01_03Rule001ThreeLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, Function.update]

/-- The same affine product in the v4.16 spelling. -/
def rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewritingAtAnyRealOrder : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting with
    id := "integration.rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewritingAtAnyRealOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:1"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
      .eq (.var "n") (.var "m")] }

theorem rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewritingAtAnyRealOrder_holds_real :
    rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewritingAtAnyRealOrder.HoldsForAllExponents .real := by
  exact rubi01_01_01_03Rule001ThreeLinearPowersRewritingAtAnyRealOrder_holds_real

theorem rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewritingAtAnyRealOrder_instance_real :
    let env : String → ℝ := fun s => if s = "b" ∨ s = "d" then 0 else if s = "m" ∨ s = "n" then 1/2 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewritingAtAnyRealOrder.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewritingAtAnyRealOrder.body := by
  norm_num [rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewritingAtAnyRealOrder, rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, Function.update]

end OSR.Rubi
