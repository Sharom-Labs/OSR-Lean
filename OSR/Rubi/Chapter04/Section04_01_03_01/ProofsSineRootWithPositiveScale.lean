module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules026To046WithPowersOfLinearInSinOrCos
public import OSR.Toolkit.TrigReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # The real square-root scale in the sine rewrite

The source domain forces both denominator roots to be nonzero. Writing
`u = sin(e+fx)`, the condition `d > 0` then gives `u > 0`, so the written
ratio `√u / √(d*u)` is locally constant. The numerator need not vanish or
match either of the affine factors in the radical.

Negative `d` belongs to a different real chart: it forces `sin(e+fx) < 0`
and the written denominator of the new integral has no real square root.
-/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

def rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale : CalculusRule :=
  { rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting with
    id := "integration.rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):40"
    conditions := [.gt (.var "d") (.int 0)] }

private theorem sqrt_mul_eq_of_pos_scale {d u : ℝ} (hd : 0 < d) (hn : √(d*u) ≠ 0) :
    0 < u ∧ √(d*u) = √d * √u := by
  have pos := (Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hn)))
  exact ⟨pos_of_mul_pos_right pos hd.le, Real.sqrt_mul hd.le _⟩

theorem rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale_holds_real_integer_exponents : rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale.Holds .real := by
  let R := rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale
  -- Evaluate the two source roots first, using the nonzero product from
  -- the written inverse. This is where the local nonvanishing enters.
  intro env guards t source
  have hd : 0 < env "d" := by
    have hg := guards (.gt (.var "d") (.int 0)) (by simp [rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using hg
  have dh := (Real.sqrt_pos.2 hd).ne'
  have near : ∀ᶠ w in 𝓝 t, (0 ≤ env "a"+env "b"*Real.sin (env "e" + env "f" * w) ∧ 0 ≤ env "d"*Real.sin (env "e" + env "f" * w)) ∧
      √(env "a"+env "b"*Real.sin (env "e" + env "f" * w)) ≠ 0 ∧ √(env "d"*Real.sin (env "e" + env "f" * w)) ≠ 0 := by
    filter_upwards [source] with w hw
    simpa [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,Defined,eval,FieldInterpretation.real] using hw
  have spec : ∀ᶠ w in 𝓝 t, 0 < Real.sin (env "e" + env "f" * w) ∧ √(env "d" * Real.sin (env "e" + env "f" * w)) = √(env "d") * √(Real.sin (env "e" + env "f" * w)) := by
    filter_upwards [near] with w hw
    exact sqrt_mul_eq_of_pos_scale hd hw.2.2
  -- The replacement integrand only introduces the unscaled sine root.
  constructor
  · intro j hj
    simp only [rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,List.mem_singleton] at hj
    subst j
    filter_upwards [near,spec] with w hw hs
    norm_num [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,Defined,eval,FieldInterpretation.real,hs.1.le,Real.sqrt_ne_zero'.2 hs.1]
    tauto
  -- For any local primitive of the new integrand, differentiate the
  -- written product after rewriting its ratio to a constant on a neighborhood.
  · intro Φ hp
    have der := hp R.integrals[0]! (by simp [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting])
    norm_num [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,eval,FieldInterpretation.real] at der
    constructor
    · filter_upwards [near,spec] with w hw hs
      norm_num [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hs.1.le]
      exact ⟨hw.1.2,dh,hs.1.ne'⟩
    · have h := der.const_mul (√(env "d"))⁻¹
      apply (h.congr_deriv _).congr_of_eventuallyEq
      · filter_upwards [spec] with w hw
        norm_num [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,eval,FieldInterpretation.real,assignmentWithIntegralValues,hw.2,Real.sqrt_ne_zero'.2 hw.1]
      · norm_num [R,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale,rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting,eval,FieldInterpretation.real,spec.self_of_nhds.2]
        ring


open OSR.FractionalPower

/-- A numerator with distinct coefficients and no discriminant restriction. -/
noncomputable def sinePositiveScaleSample (v : String) : ℝ :=
  if v = "a" ∨ v = "A" then 2 else if v = "e" then Real.pi / 2 else 1

theorem rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale_instance :
    let r := rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale
    (∀ c ∈ r.conditions, Condition.Holds .real sinePositiveScaleSample c) ∧
    Defined .real (Function.update sinePositiveScaleSample "x" 0) r.body := by
  have hs : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
  norm_num [rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewritingWithPositiveScale, rubi04_01_03_01Rule040LinearInSinOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting, sinePositiveScaleSample,
    Condition.Holds, Defined, eval, FieldInterpretation.real, Function.update, hs]

/-- A negative scale can define the source but not the new real sine root. -/
theorem sineRootNegativeScaleObstruction :
    let u : ℝ := Real.sin (-Real.pi / 2)
    0 < 2 + u ∧ 0 < (-1 : ℝ) * u ∧ ¬ 0 ≤ u := by
  rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  norm_num

end
end OSR.Rubi
