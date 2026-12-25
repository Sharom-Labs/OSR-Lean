module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.EllipticArc
import OSR.Toolkit.ReciprocalRoots
import OSR.Toolkit.SlitRoots

@[expose] public section

/-! # Powers of `cos y` for `y = arctan w`

`cos y = 1/√(1 + w²)`, and `(1/√z)^(2 q) = 1/z^q` holds for every exponent `q`, over ℝ for `z > 0` and over ℂ off the branch cut of
the square root. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `(1/√z)^(2 q) = 1/z^q`. -/
def InverseRootPowerLaw {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
  ∀ z q : 𝕜, SquareRootDefinedAndNonzero I z → P.powDefined z q ∧ P.powDefined (I.root z 2)⁻¹ (2 * q) ∧
    P.pow (I.root z 2)⁻¹ (2 * q) = (P.pow z q)⁻¹

theorem InverseRootPowerLaw.realWithHeads (E : HeadInterpretation ℝ) : InverseRootPowerLaw (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) := fun z q hz => by
  have L := InterpretationLaws.realWithHeads E
  have h0 : 0 < z := squareRootDefinedAndNonzero_real_iff_pos.1 hz
  have h1 : (FieldInterpretation.real.withHeadInterpretation E).root z 2 = z ^ (2⁻¹ : ℝ) := by rw [← L.pow_half z hz.2]; rfl
  have h2 : 0 < (z ^ (2⁻¹ : ℝ))⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos h0 _)
  refine ⟨.inl h0, .inl (h1 ▸ h2), ?_⟩
  rw [h1]
  change ((z ^ (2⁻¹ : ℝ))⁻¹) ^ (2 * q) = (z ^ q)⁻¹
  rw [Real.inv_rpow (Real.rpow_pos_of_pos h0 _).le, ← Real.rpow_mul h0.le]
  congr 2
  ring

theorem InverseRootPowerLaw.complex_away_from_log_cut (E : HeadInterpretation ℂ) : InverseRootPowerLaw (complexAwayFromLogCut E) (powerAwayFromLogCut E) := fun z q hz => by
  have L := InterpretationLaws.complex_away_from_log_cut E
  have h0 : z ∈ Complex.slitPlane := (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1 hz
  have h1 : (complexAwayFromLogCut E).root z 2 = Complex.exp (Complex.log z * 2⁻¹) := by
    rw [← L.pow_half z hz.2]
    exact Complex.cpow_def_of_ne_zero hz.2 _
  have h3 : (Complex.log z * 2⁻¹).im = z.arg / 2 := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]
    ring
  have h4 := Complex.neg_pi_lt_arg z
  have h5 := Complex.arg_le_pi z
  have hpi := Real.pi_pos
  have h6 : (Complex.exp (Complex.log z * 2⁻¹))⁻¹ = Complex.exp (-(Complex.log z * 2⁻¹)) := (Complex.exp_neg _).symm
  have h7 : Complex.exp (-(Complex.log z * 2⁻¹)) ∈ Complex.slitPlane := by
    have h8 : z.arg ≠ Real.pi := (Complex.mem_slitPlane_iff_arg.1 h0).1
    have h9 : z.arg < Real.pi := lt_of_le_of_ne h5 h8
    refine .inl ?_
    rw [Complex.exp_re]
    refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩) <;> rw [Complex.neg_im, h3] <;> linarith
  have h8 : Complex.log (Complex.exp (-(Complex.log z * 2⁻¹))) = -(Complex.log z * 2⁻¹) := by
    apply Complex.log_exp <;> rw [Complex.neg_im, h3] <;> linarith
  refine ⟨.inl h0, .inl (by rw [h1, h6]; exact h7), ?_⟩
  rw [h1, h6]
  change Complex.exp (-(Complex.log z * 2⁻¹)) ^ (2 * q) = (z ^ q)⁻¹
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), h8, Complex.cpow_def_of_ne_zero hz.2, ← Complex.exp_neg]
  congr 1
  ring

end OSR.Toolkit
