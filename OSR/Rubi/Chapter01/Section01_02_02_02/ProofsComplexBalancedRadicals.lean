module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules026To041AndVersion4_16Rules001To005OfXPower -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Toolkit.BalancedRootFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Instance: `a = 1`, `c = -1`, `b = 1`, at `x = 1/2`. -/
theorem rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting_holds_complex :
    rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let I := FieldInterpretation.complex
  let L := InterpretationLaws.complex
  let N := InterpretationLawsNearPoint.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hcs t hF => ?_
  simp only [rubi01_02_02_02Rule034XSquaredOverSqrtQuarticTrinomialRewriting, assignmentWithIntegrals, AllIntegrandsDefined] at hcs hF ⊢
  read_rule at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at hcs hF ⊢
  have p4 (x : ℂ) : PowerExtension.complex.pow x 4 = x ^ 4 := by simpa using L.pow.pow_int x 4
  simp only [L.pow.pow_two, L.pow.pow_neg_one, p4] at *
  casesm* _ ∧ _
  have hc' : I.lt c 0 := by assumption
  have hneg : I.lt 0 (-1 * c) := by simpa using N.lt_neg _ hc'
  have hd : I.lt 0 (b ^ 2 + -1 * 4 * a * c) := by assumption
  have hD := (N.root_of_pos _ hd).1
  have hC := (N.root_of_pos _ hneg).1
  have s0 := (N.root_of_pos _ (N.root_lt _ hneg)).2
  have hw : I.rootDefined (a + b * t ^ 2 + c * t ^ 4) 2 := by assumption
  have w0 : I.root (a + b * t ^ 2 + c * t ^ 4) 2 ≠ 0 := by assumption
  obtain ⟨hu, hv, u0, v0, he⟩ := N.even_quartic_root_factors hc' hd hw w0
  refine ⟨?_, ?_, ?_⟩
  · simp only [ne_eq, mul_eq_zero, not_or, one_mul]
    repeat' first | assumption | trivial | apply And.intro
  · exact hC
  · generalize I.root (b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * t ^ 2) 2 = U at u0 he ⊢
    generalize I.root (-1 * b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + -1 * 2 * c * t ^ 2) 2 = V at v0 he ⊢
    generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = W at w0 he ⊢
    generalize I.root (-1 * c) 2 = S at s0 he ⊢
    rw [he]
    field_simp

end OSR.Rubi
