module

public import OSR.HeadSemantics
public import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Definedness of a conjugate binomial power -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

/-- For a positive real midpoint and positive real scale, if one conjugate
lies on the slit, the scaled product lies there too. At integral order only
nonvanishing of that product is needed. -/
theorem complex_conjugate_power_defined {E : HeadInterpretation ℂ} {U C D F a p : ℂ}
    (ha : (∃ j : ℤ, p = j) ∨ FieldInterpretation.complex.lt 0 a)
    (hc : (∃ j : ℤ, p = j) ∨ FieldInterpretation.complex.lt 0 C)
    (hs : D + F = 2 * a) (he : U = C * (D * F))
    (h : (PowerExtension.complexWithHeads E).powDefined U p) :
    (PowerExtension.complexWithHeads E).powDefined F p := by
  have L := InterpretationLaws.complexWithHeads E
  by_cases hp : ∃ j : ℤ, p = j
  · obtain ⟨j, rfl⟩ := hp
    exact L.pow.int_defined _ _ (right_ne_zero_of_mul (right_ne_zero_of_mul (he ▸ L.pow.ne_zero _ _ h)))
  refine .inl ?_
  obtain hslt | ⟨_, hpi⟩ := h
  · by_contra hF
    have hF' := not_or.mp (Complex.mem_slitPlane_iff.not.mp hF)
    have hFre := le_of_not_gt hF'.1
    have hFim := not_not.mp hF'.2
    have ha := ha.resolve_left hp
    have hc := hc.resolve_left hp
    have hDim : D.im = 0 := by simpa [hFim, ha.2.1] using congrArg Complex.im hs
    have hDre : 0 ≤ D.re := by
      have hre := congrArg Complex.re hs
      simp at hre
      have hapos : 0 < a.re := ha.2.2
      linarith only [hapos, hFre, hre]
    have hUre : U.re ≤ 0 := by
      rw [he]
      simp only [Complex.mul_re, hFim, hDim, hc.2.1, zero_mul, mul_zero, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hc.2.2.le (mul_nonpos_of_nonneg_of_nonpos hDre hFre)
    have hUim : U.im = 0 := by simp [he, Complex.mul_im, hFim, hDim, hc.2.1]
    exact (Complex.mem_slitPlane_iff.mp hslt).elim (not_lt_of_ge hUre) (fun hn => hn hUim)
  · exact False.elim (hp hpi)

end OSR.Toolkit
