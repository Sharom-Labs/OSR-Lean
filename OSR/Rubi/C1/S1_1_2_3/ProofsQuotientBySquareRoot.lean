module

public import OSR.Rubi.C1.S1_1_2_3.Stated
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.SquareRootCalc
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.1.2.3: substitution of a quotient by a square root

Rules with `y = N/√D`.
-/

namespace OSR.Rubi.S1_1_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule12_source_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (Q : RootCalc I) :
    AntiderivSubstHoldsF I P "x" rule12_source.conditions rule12_source.body rule12_source.result rule12_source.integrals rule12_source.substs := by
  refine L.subst_value fun env hc => ?_
  simp only [rule12_source] at hc ⊢
  read_rule at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc ⊢
  have a0 := hc
  refine ⟨1, fun v => v * (I.root (a + b * v ^ 2) 2)⁻¹, fun v => by read_rule, fun t hF => ?_⟩
  have hF := hF.self_of_nhds
  read_rule at hF ⊢
  obtain ⟨r, h0⟩ := hF
  have r0 := left_ne_zero_of_mul h0
  have x0 := right_ne_zero_of_mul h0
  have sq := Q.sq _ r
  have hD : HasStrictDerivAt (fun w => a + b * w ^ 2) (2 * b * t) t :=
    (((hasStrictDerivAt_id t).fun_pow 2).const_mul b |>.const_add a).congr_deriv (by simp; ring)
  have hd := (L.strict_over_sqrt Q (hasStrictDerivAt_id t) hD r r0).congr_deriv (g' := a * (I.root (a + b * t ^ 2) 2 ^ 3)⁻¹)
    (by simp only [id]; ring)
  have e1 : c + -1 * (b * c + -1 * a * d) * (t * (I.root (a + b * t ^ 2) 2)⁻¹) ^ 2 =
      a * (c + d * t ^ 2) * (I.root (a + b * t ^ 2) 2 ^ 2)⁻¹ := by
    generalize I.root (a + b * t ^ 2) 2 = R at sq r0 ⊢
    field_simp
    linear_combination c * sq
  refine ⟨_, ⟨r, r0⟩, hd, mul_ne_zero a0 (inv_ne_zero (pow_ne_zero 3 r0)), ?_, ?_, fun z => (one_mul z).symm⟩
  · rw [e1]; exact mul_ne_zero (mul_ne_zero a0 x0) (inv_ne_zero (pow_ne_zero 2 r0))
  · rw [e1]
    generalize I.root (a + b * t ^ 2) 2 = R at r0 ⊢
    generalize c + d * t ^ 2 = X at x0 ⊢
    field_simp

theorem rule12_source_fractional_real : rule12_source.HoldsF .real :=
  rule12_source_subst Laws.real (.real _)

theorem rule12_source_fractional_complex : rule12_source.HoldsF .complex :=
  rule12_source_subst Laws.complex (.complex _)

end OSR.Rubi.S1_1_2_3
