module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules107To126WithSqrtOfQuadraticBinomialAndGeneralForms
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.HalfRoot
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.ScaledRootRatio
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: complex square-root rewritings -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed square-root ratio, with the new radicand off its cut. -/
def rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts : CalculusRule := { rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting with
  id := "integration.rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.pow (.var "a") (.int (-1)))))]
  description := "Square-root normalization away from the cut of the new radicand" }

def rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = 4`, `c = d = 1`, at `x = (1 + Complex.I) / 2`. -/
theorem rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewritingAwayFromBranchCuts, rubi01_01_02_08Rule121OneOverProductOfXAndSqrtLinearAndSqrtQuadraticBinomialRewriting, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ⊢
  casesm* _ ∧ _
  have hA : a ≠ 0 := by assumption
  have hB : b ≠ 0 := by assumption
  let W : ℂ → ℂ := fun x => a + b * x ^ 2
  let U : ℂ → ℂ := fun x => 1 + b * x ^ 2 * a⁻¹
  have fac : ∀ x, U x = a⁻¹ * W x := fun x => by dsimp [U, W]; field_simp [hA]
  have hd : HasDerivAt W (b * (2 * t)) t := by
    simpa [W] using (((hasDerivAt_id' t).fun_pow 2).const_mul b).const_add a
  have slope : HasNonzeroDerivativeNear t U := by
    refine (((HasNonzeroDerivativeNear.sq t).const_mul (mul_ne_zero hB (inv_ne_zero hA))).const_add 1).congr ?_
    intro x
    dsimp [U]; ring
  refine ⟨⟨.of_forall (fun _ => hA), slope⟩, fun cut => ?_⟩
  have hW : I.rootDefined (W t) 2 := by assumption
  have hU : I.rootDefined (U t) 2 := rootDefined_complex_of_mem_slitPlane E cut
  have u0 : U t ≠ 0 := Complex.slitPlane_ne_zero cut
  have w0 : W t ≠ 0 := fun h => u0 (by rw [fac, h, mul_zero])
  have uR := (L.root_sq_eq_and_root_ne_zero ⟨hU, u0⟩).2.2.2
  have wR := (L.root_sq_eq_and_root_ne_zero ⟨hW, w0⟩).2.2.2
  refine ⟨?_, ?_, L.hasDerivAt_scaled_root_div_root_eq_zero (inv_ne_zero hA) hd hW w0 hU fac, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or, mul_inv, one_mul] at *
  all_goals casesm* _ ∧ _
  all_goals try (solve | repeat' apply And.intro <;> first | assumption | trivial)
  generalize I.root (U t) 2 = R at uR ⊢
  generalize I.root (W t) 2 = S at wR ⊢
  field_simp

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Factor the quadratic when the constant discriminant root is defined. -/
def rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant : CalculusRule := { rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting with
  id := "integration.rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant"
  conditions := rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting.conditions ++ [.defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))]
  description := "Factor the quadratic when the constant discriminant root is defined" }

def rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant.heads : List HeadSemantics := []

/-- Instance: `a = c = d = e = 1`, `b = -1`, at `x = 1/2`. -/
theorem rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant.heads rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have O := InterpretationLawsNearPoint.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have onePos : I.lt 0 1 := by simpa using O.lt_nat 1 one_ne_zero
  refine L.reduction_holds_of_constant_quotient (by decide) (fun env hc t hF => ?_) (fun _ _ _ _ _ _ => rfl)
  simp only [rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewritingDefinedDiscriminant, rubi01_01_02_08Rule107OneOverProductOfSqrtXAndLinearAndSqrtQuadraticBinomialRewriting, List.cons_append, List.nil_append] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [L.pow.pow_two, L.pow.pow_neg_one] at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc hF ⊢
  casesm* _ ∧ _
  have hW : I.rootDefined (a + b * t ^ 2) 2 := by assumption
  have hD : I.rootDefined (-1 * b * a⁻¹) 2 := by assumption
  have hq := L.root_sq _ hD
  generalize I.root (-1 * b * a⁻¹) 2 = q at *
  have ha : I.lt 0 a := by assumption
  have ha0 := (O.root_of_pos a ha).2
  have nprod : I.root (e * t) 2 * (c + d * t) * I.root (a + b * t ^ 2) 2 ≠ 0 := by assumption
  have w0 := (L.radicand_ne_zero_of_root_ne_zero ⟨hW, right_ne_zero_of_mul nprod⟩).2
  have eW : a * (a⁻¹ * (a + b * t ^ 2)) = a + b * t ^ 2 := by field_simp
  have hNorm := O.root_mul_eq_root_mul_root a (a⁻¹ * (a + b * t ^ 2)) ha (eW.symm ▸ hW)
  rw [eW] at hNorm
  have eUV : (1 + -1 * q * t) * (1 + q * t) = a⁻¹ * (a + b * t ^ 2) := by
    have hinv := mul_inv_cancel₀ ha0
    linear_combination -t^2 * hq - hinv
  have hUV := O.root_mul_of_positive_weighted_sum (1 + -1 * q * t) (1 + q * t) 1 1 onePos onePos (by ring)
  have hUVd := hUV.1.1 (eUV.symm ▸ hNorm.1)
  have hUVeq := hUV.2 (eUV.symm ▸ hNorm.1)
  rw [eUV] at hUVeq
  have hW_eq := hNorm.2.trans (congrArg (I.root a 2 * ·) hUVeq)
  obtain ⟨hU, hV⟩ := hUVd
  have UV0 := eUV.symm ▸ mul_ne_zero (inv_ne_zero ha0) w0
  have uR := (L.root_sq_eq_and_root_ne_zero ⟨hU, left_ne_zero_of_mul UV0⟩).2.2.2
  have vR := (L.root_sq_eq_and_root_ne_zero ⟨hV, right_ne_zero_of_mul UV0⟩).2.2.2
  have aD := (O.root_of_pos a ha).1
  have aR := (L.root_sq_eq_and_root_ne_zero ⟨aD, ha0⟩).2.2.2
  refine ⟨?_, ?_, ?_⟩
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or, mul_inv, one_mul] at *
  all_goals casesm* _ ∧ _
  all_goals try (solve | repeat' apply And.intro <;> first | assumption | trivial)
  rw [hW_eq]
  generalize I.root (1 + -1 * q * t) 2 = U at uR ⊢
  generalize I.root (1 + q * t) 2 = V at vR ⊢
  generalize I.root a 2 = A at aR ⊢
  field_simp

end

end OSR.Rubi
