module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.1.2.3: substitution of a quotient by a square root

Rules with `y = N/√D`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution.conditions rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution.body rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution.result rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution.integrals rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution.substs := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  simp only [rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution] at hc ⊢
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
  have hd := (L.hasStrictDerivAt_div_root Q (hasStrictDerivAt_id t) hD r r0).congr_deriv (g' := a * (I.root (a + b * t ^ 2) 2 ^ 3)⁻¹)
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

theorem rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution_holds_real : rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.real (.real _)

theorem rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution_holds_complex : rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_03Rule012OneOverProductOfSqrtQuadraticBinomialAndQuadraticBinomialSubstitution_holds_of_laws InterpretationLaws.complex (.complex _)

end OSR.Rubi
