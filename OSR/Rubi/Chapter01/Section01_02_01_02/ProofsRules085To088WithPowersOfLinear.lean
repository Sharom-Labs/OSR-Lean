module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LinearFactorsOfQuadratic
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_01_02Rule088LinearPowerTimesPowerOfQuadraticInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_01_02Rule088LinearPowerTimesPowerOfQuadraticInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_02_01_02Rule088LinearPowerTimesPowerOfQuadraticInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_01_02Rule088LinearPowerTimesPowerOfQuadraticInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the printed cube-root ratio where its new bases are off the cut. -/
def rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewriting with
  id := "integration.rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts"
  conditions := rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  offCutComplex := [(.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))),
    (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))]
  description := "Quadratic cube-root rewriting away from the new cuts" }

def rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = 2/9`, `b = c = e = 1`, `d = 0`, near `x = 1`. -/
theorem rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts.heads rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAwayFromBranchCuts, rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewriting, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [L.pow.pow_two, L.pow.pow_neg_one, complex_root_two_defined_iff E, one_mul, inv_three_int_or_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  have hD : I.rootDefined (b ^ 2 + -1 * 4 * a * c) 2 := (complex_root_two_defined_iff E _).2 (by assumption)
  have hq := L.root_sq _ hD
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = q at *
  have hne : (4 : ℂ) * c ≠ 0 := mul_ne_zero (by norm_num) hc0
  refine ⟨⟨⟨.of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hc0)⟩,
    .of_forall (fun _ => by tauto), hasNonzeroDerivativeNear_affine_of_slope_ne_zero (mul_ne_zero two_ne_zero hc0)⟩,
    fun ⟨cut1, cut2⟩ => ?_⟩
  have pu : P.powDefined (b + q + 2 * c * t) 3⁻¹ := .inl cut1
  have pv : P.powDefined (b + -1 * q + 2 * c * t) 3⁻¹ := .inl cut2
  have pw : P.powDefined (a + b * t + c * t ^ 2) 3⁻¹ := by assumption
  have fac (x : ℂ) : a + b * x + c * x ^ 2 = (4 * c)⁻¹ * ((b + q + 2 * c * x) * (b + -1 * q + 2 * c * x)) := by
    rw [mul_comm (b + q + 2 * c * x), quadratic_discriminant_factors hq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  have hu (k : ℂ) : HasDerivAt (fun x => k + 2 * c * x) (2 * c) t := by
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul (2 * c)).const_add k)
  refine ⟨?_, ?_, L.hasDerivAt_product_powers_div_power_eq_zero (inv_ne_zero hne) fac (hu _) (hu _) pu pv pw, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or] at *
  all_goals have nu := L.alg.ne_zero _ _ pu
  all_goals have nv := L.alg.ne_zero _ _ pv
  · repeat' apply And.intro
    all_goals first | assumption | trivial | tauto
  · repeat' apply And.intro
    all_goals first | assumption | trivial | tauto
  · simp only [mul_inv, one_mul]
    generalize P.pow (b + q + 2 * c * t) 3⁻¹ = U at nu ⊢
    generalize P.pow (b + -1 * q + 2 * c * t) 3⁻¹ = V at nv ⊢
    generalize P.pow (a + b * t + c * t ^ 2) 3⁻¹ = W at *
    generalize d + e * t = J at *
    field_simp

end

end OSR.Rubi
