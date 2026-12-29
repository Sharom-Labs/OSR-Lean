module

public import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticPiComplex

@[expose] public noncomputable section

/-! # Principal kernel charts and their constant roots -/

namespace OSR.Toolkit
open OSR Filter Topology

/-- Near any point, finitely many varying or slit-valued kernels are simultaneously on their charts. -/
theorem frequently_on_kernel_chart {A : Expr → ℂ → Prop} {f : Expr → ℂ → ℂ}
    {es : List Expr} (h : ∀ t : ℂ, ∀ᶠ s in 𝓝[≠] t, ∀ e ∈ es,
      (∀ᶠ v in 𝓝 s, A e v) ∧ (HasNonzeroDerivativeNear s (f e) ∨ ∀ᶠ v in 𝓝 s, f e v ∈ Complex.slitPlane))
    (t : ℂ) : ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, ∀ e ∈ es, A e v ∧ f e v ∈ Complex.slitPlane := by
  induction es generalizing t with
  | nil => exact .of_forall fun _ => .of_forall fun _ => by simp
  | cons e es ih =>
    have h1 := ih (fun t => (h t).mono fun s hs e he => hs e (List.mem_cons_of_mem _ he)) t
    refine frequently_nhds_iff.2 fun U hU hUo => ?_
    obtain ⟨s₀, hsU₀, hs₀⟩ := frequently_nhds_iff.1 h1 U hU hUo
    have hU₀ : ∀ᶠ s in 𝓝 s₀, s ∈ U := hUo.mem_nhds hsU₀
    obtain ⟨s, ⟨hsU, hs⟩, hp⟩ := (((hU₀.and hs₀.eventually_nhds).filter_mono nhdsWithin_le_nhds).and (h s₀)).exists
    obtain ⟨hd, h2⟩ := hp e List.mem_cons_self
    have h3 : ∃ᶠ q in 𝓝 s, ∀ᶠ v in 𝓝 q, f e v ∈ Complex.slitPlane :=
      h2.elim (·.frequently_slitPlane) fun h => (eventually_eventually_nhds.2 h).frequently
    have hU₁ : ∀ᶠ v in 𝓝 s, v ∈ U := hUo.mem_nhds hsU
    obtain ⟨q, hq, hqU, hqs, hqd⟩ := (h3.and_eventually (hU₁.and
      ((eventually_eventually_nhds.2 hs).and (eventually_eventually_nhds.2 hd)))).exists
    refine ⟨q, hqU, ?_⟩
    filter_upwards [hq, hqs, hqd] with v h4 h5 h6
    exact List.forall_mem_cons.2 ⟨⟨h6, h4⟩, h5⟩

/-- The principal square root on the negative real axis uses the upper argument. -/
theorem complex_sqrt_neg_four : ComplexFunctions.sqrt (-4 : ℂ) = 2 * Complex.I := by
  rw [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero (by norm_num : (-4 : ℂ) ≠ 0)]
  rw [show (-4 : ℂ) = ((4 : ℝ) : ℂ) * (-1) by norm_num, Complex.log_ofReal_mul (by norm_num) (by norm_num),
    Complex.log_neg_one, add_mul, Complex.exp_add]
  rw [show (Real.pi : ℂ) * Complex.I * 2⁻¹ = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]
  have hs := complex_sqrt_ofReal (show (0 : ℝ) ≤ 4 by norm_num)
  have e : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e] at hs
  congr 1
  have hs' : ComplexFunctions.sqrt ((4 : ℝ) : ℂ) = 2 := by simpa using hs
  calc
    Complex.exp ((Real.log 4 : ℂ) * 2⁻¹) = ComplexFunctions.sqrt ((4 : ℝ) : ℂ) := by
      rw [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero (by norm_num : ((4 : ℝ) : ℂ) ≠ 0),
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4)]
    _ = 2 := hs'

end OSR.Toolkit
