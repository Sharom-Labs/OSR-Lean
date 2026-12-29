module

public import OSR.FractionalPower.PrincipalValues.Statement
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section

/-! Regular source neighborhoods for repeated Euler-radical counterexamples. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem euler_witness_sqrt_four_real : Real.sqrt (4 : ℝ) = 2 := by
  convert Real.sqrt_sq (show 0 ≤ (2 : ℝ) by norm_num) using 1; norm_num

theorem euler_sample_real (e : ℝ) (he : 0 < 3 + e + 2) : ∀ᶠ v : ℝ in 𝓝 1,
    0 < v ∧ 0 < 1 + 2 * v + v ^ 2 ∧ 0 < 3 + e * v + Real.sqrt (1 + 2 * v + v ^ 2) := by
  have hQ : ContinuousAt (fun v : ℝ => 1 + 2 * v + v ^ 2) 1 := by fun_prop
  have hY : ContinuousAt (fun v : ℝ => 3 + e * v + Real.sqrt (1 + 2 * v + v ^ 2)) 1 := by fun_prop
  exact (lt_mem_nhds (by norm_num)).and ((hQ.eventually (lt_mem_nhds (by norm_num))).and
    (hY.eventually (lt_mem_nhds (by simpa only [one_pow, mul_one, show (1 + 2 + 1 : ℝ) = 4 by norm_num,
      euler_witness_sqrt_four_real] using he))))

theorem euler_sample_complex (e : ℂ) (he : 0 < (3 + e + 2).re) : ∀ᶠ v : ℂ in 𝓝 1,
    v ∈ Complex.slitPlane ∧ 1 + 2 * v + v ^ 2 ∈ Complex.slitPlane ∧
    0 < (3 + e * v + ComplexFunctions.sqrt (1 + 2 * v + v ^ 2)).re := by
  have hQ : ContinuousAt (fun v : ℂ => 1 + 2 * v + v ^ 2) 1 := by fun_prop
  have hp : (fun v : ℂ => 1 + 2 * v + v ^ 2) 1 ∈ Complex.slitPlane := by
    norm_num [Complex.mem_slitPlane_iff]
  have hs : ContinuousAt (fun v : ℂ => ComplexFunctions.sqrt (1 + 2 * v + v ^ 2)) 1 :=
    (show ContinuousAt ComplexFunctions.sqrt ((fun v : ℂ => 1 + 2 * v + v ^ 2) 1) from
      continuousAt_cpow_const hp).comp (f := fun v : ℂ => 1 + 2 * v + v ^ 2) hQ
  have hlin : ContinuousAt (fun v : ℂ => 3 + e * v) 1 := by fun_prop
  have hv : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
  exact hv.and ((hQ.eventually (Complex.isOpen_slitPlane.mem_nhds hp)).and
    ((Complex.continuous_re.continuousAt.comp (hlin.add hs)).eventually
      (lt_mem_nhds (by simpa only [Function.comp_apply, Pi.add_apply, one_pow, mul_one, show (1 + 2 + 1 : ℂ) = 4 by norm_num,
        complex_sqrt_four, euler_witness_sqrt_four_real, Complex.ofReal_ofNat] using he))))

/-- The primitive is not needed to refute a reduction whose residual integrand
already has no value on the source neighborhood. -/
theorem not_holdsOnDomain_of_reduction_residual_undefined_on {𝕜 : Type}
    [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {r : CalculusRule} {D : (String → 𝕜) → Expr → Prop}
    {C : (String → 𝕜) → Condition → Prop} {source : Expr} (hshape : r.shape = .antiderivRec)
    (env : String → 𝕜) (t : 𝕜) (hc : ∀ c ∈ r.conditions, C env c)
    (hF : ∀ᶠ v in 𝓝 t, D (Function.update env r.x v) source)
    (i : String × Expr) (hi : i ∈ r.integrals)
    (hG : ¬ D (Function.update env r.x t) i.2) :
    ¬ r.HoldsOnDomain I P D C source := by
  simp only [CalculusRule.HoldsOnDomain, hshape]
  intro h
  exact hG ((h env hc t hF).1 i hi).self_of_nhds

end OSR.Toolkit
