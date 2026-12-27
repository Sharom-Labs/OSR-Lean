module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.Core.FractionalEntry
import OSR.SymbolicDerivative.Laws

@[expose] public section
noncomputable section

/-! # Section 1.1: a point on the branch cut, and a half that is not an integer -/

namespace OSR.Rubi.Section01_01

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

/-- The square crosses the negative real axis at i. Approach i from the left. -/
theorem complex_half_log_sq_not_continuousAt_I : ¬ ContinuousAt (fun z : ℂ => Complex.log (z*z) * (2 : ℂ)⁻¹) Complex.I := by
  intro hc
  have path : Tendsto (fun x : ℝ => (x : ℂ) + Complex.I) (𝓝[<] 0) (𝓝 Complex.I) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt
      (s := Set.Iio (0 : ℝ)) (x := 0)).tendsto.add_const Complex.I
  have sq : Tendsto (fun x : ℝ => ((x : ℂ) + Complex.I) * (x + Complex.I))
      (𝓝[<] 0) (𝓝[{z : ℂ | z.im < 0}] (-1)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using path.mul path, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x < 0 at hx
    simp [Complex.mul_im, hx]
  have below := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1)
    (by norm_num) (by norm_num)
  have eq := tendsto_nhds_unique (hc.tendsto.comp path) ((below.comp sq).mul_const (2 : ℂ)⁻¹)
  have hi := congrArg Complex.im eq
  norm_num [Complex.log_neg_one, Complex.mul_im] at hi
  linarith [Real.pi_pos]

end

section
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- If `m + 1/2` is an integer, `m` is not. -/
theorem not_int_of_add_half_int {m : ℝ} {n : ℤ} (hn : m + 2⁻¹ = n) : ¬∃ k : ℤ, m = k := by
  rintro ⟨k, rfl⟩
  have : ((2 * (n - k) : ℤ) : ℝ) = 1 := by push_cast; linarith
  have : 2 * (n - k) = 1 := by exact_mod_cast this
  omega

end

end OSR.Rubi.Section01_01
