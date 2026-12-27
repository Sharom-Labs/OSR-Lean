module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules028To063OfQuadraticBinomialTimesOrOverSqrtQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules077To087OfOneOverProductOfQuadraticBinomialAndSqrtQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedUnreleasedRules092To099AndVersion4_16Rules007To042OfPowersOfQuadraticBinomialAndQuartic
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules026To050OfQuadraticBinomial -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules051To060WithPowersOfQuadraticBinomial -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules061To066WithPowersOfQuadraticBinomial -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules067To072OfQuadraticBinomialByExpansion -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules073To080WithPowersOfQuadraticBinomial -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules110To114AndUnreleasedRule092AndVersion4_16Rules007To042 -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsUnreleasedRules093To095OfProductOfQuadraticBinomialAndSqrtQuarticBinomialByExpansion -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BalancedRootFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Instance: `a = 1`, `c = -1`, `b = 1`, `d = 1`, `e = 2`, at `x = 1/2`. -/
theorem rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting_holds_complex :
    rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let I := FieldInterpretation.complex
  let L := InterpretationLaws.complex
  let N := InterpretationLawsNearPoint.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hcs t hF => ?_
  simp only [rubi01_02_02_03Rule032QuadraticBinomialOverSqrtQuarticTrinomialRewriting, assignmentWithIntegrals, AllIntegrandsDefined] at hcs hF ⊢
  read_rule at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hcs hF ⊢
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

/-- Instance: `a = 1`, `c = -1`, `d = 1`, `e = 2`, at `x = 1/2`. -/
theorem rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting_holds_complex :
    rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let I := FieldInterpretation.complex
  let L := InterpretationLaws.complex
  let N := InterpretationLawsNearPoint.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hcs t hF => ?_
  simp only [rubi01_02_02_03Rule033QuadraticBinomialOverSqrtQuarticBinomialRewriting, assignmentWithIntegrals, AllIntegrandsDefined] at hcs hF ⊢
  read_rule at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at hcs hF ⊢
  have p4 (x : ℂ) : PowerExtension.complex.pow x 4 = x ^ 4 := by simpa using L.pow.pow_int x 4
  simp only [L.pow.pow_two, L.pow.pow_neg_one, p4] at *
  casesm* _ ∧ _
  have hc' : I.lt c 0 := by assumption
  have hneg : I.lt 0 (-1 * c) := by simpa using N.lt_neg _ hc'
  have ha : I.lt 0 a := by assumption
  have hd : I.lt 0 (-1 * a * c) := by
    rw [show -1 * a * c = a * (-1 * c) by ring]
    exact N.lt_mul _ _ ha hneg
  have hD := (N.root_of_pos _ hd).1
  have hC := (N.root_of_pos _ hneg).1
  have s0 := (N.root_of_pos _ (N.root_lt _ hneg)).2
  have hw : I.rootDefined (a + c * t ^ 4) 2 := by assumption
  have w0 : I.root (a + c * t ^ 4) 2 ≠ 0 := by assumption
  obtain ⟨hu, hv, u0, v0, he⟩ := N.even_quartic_binomial_root_factors ha hc' hw w0
  refine ⟨?_, ?_, ?_⟩
  · simp only [ne_eq, mul_eq_zero, not_or, one_mul]
    repeat' first | assumption | trivial | apply And.intro
  · exact hC
  · generalize I.root (I.root (-1 * a * c) 2 + c * t ^ 2) 2 = U at u0 he ⊢
    generalize I.root (I.root (-1 * a * c) 2 + -1 * c * t ^ 2) 2 = V at v0 he ⊢
    generalize I.root (a + c * t ^ 4) 2 = W at w0 he ⊢
    generalize I.root (-1 * c) 2 = S at s0 he ⊢
    rw [he]
    field_simp

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Instance: `a = 1`, `c = -1`, `b = 1`, `d = 1`, `e = 2`, at `x = 1/2`. -/
theorem rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex :
    rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let I := FieldInterpretation.complex
  let L := InterpretationLaws.complex
  let N := InterpretationLawsNearPoint.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hcs t hF => ?_
  simp only [rubi01_02_02_03Rule079OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting, assignmentWithIntegrals, AllIntegrandsDefined] at hcs hF ⊢
  read_rule at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hcs hF ⊢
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
  have den : (d + e * t ^ 2) * I.root (a + b * t ^ 2 + c * t ^ 4) 2 ≠ 0 := by assumption
  have w0 := right_ne_zero_of_mul den
  have d0 := left_ne_zero_of_mul den
  obtain ⟨hu, hv, u0, v0, he⟩ := N.even_quartic_root_factors hc' hd hw w0
  refine ⟨?_, ?_, ?_⟩
  · simp only [ne_eq, mul_eq_zero, not_or, one_mul]
    repeat' first | assumption | trivial | apply And.intro
  · exact hC
  · generalize I.root (b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * t ^ 2) 2 = U at u0 he ⊢
    generalize I.root (-1 * b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + -1 * 2 * c * t ^ 2) 2 = V at v0 he ⊢
    generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = W at w0 he ⊢
    generalize I.root (-1 * c) 2 = S at s0 he ⊢
    rw [mul_assoc (d + e * t ^ 2), he]
    field_simp

/-- Instance: `a = 1`, `c = -1`, `d = 1`, `e = 2`, at `x = 1/2`. -/
theorem rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_complex :
    rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let I := FieldInterpretation.complex
  let L := InterpretationLaws.complex
  let N := InterpretationLawsNearPoint.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hcs t hF => ?_
  simp only [rubi01_02_02_03Rule080OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting, assignmentWithIntegrals, AllIntegrandsDefined] at hcs hF ⊢
  read_rule at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at hcs hF ⊢
  have p4 (x : ℂ) : PowerExtension.complex.pow x 4 = x ^ 4 := by simpa using L.pow.pow_int x 4
  simp only [L.pow.pow_two, L.pow.pow_neg_one, p4] at *
  casesm* _ ∧ _
  have hc' : I.lt c 0 := by assumption
  have hneg : I.lt 0 (-1 * c) := by simpa using N.lt_neg _ hc'
  have ha : I.lt 0 a := by assumption
  have hd : I.lt 0 (-1 * a * c) := by
    rw [show -1 * a * c = a * (-1 * c) by ring]
    exact N.lt_mul _ _ ha hneg
  have hD := (N.root_of_pos _ hd).1
  have hC := (N.root_of_pos _ hneg).1
  have s0 := (N.root_of_pos _ (N.root_lt _ hneg)).2
  have hw : I.rootDefined (a + c * t ^ 4) 2 := by assumption
  have den : (d + e * t ^ 2) * I.root (a + c * t ^ 4) 2 ≠ 0 := by assumption
  have w0 := right_ne_zero_of_mul den
  have d0 := left_ne_zero_of_mul den
  obtain ⟨hu, hv, u0, v0, he⟩ := N.even_quartic_binomial_root_factors ha hc' hw w0
  refine ⟨?_, ?_, ?_⟩
  · simp only [ne_eq, mul_eq_zero, not_or, one_mul]
    repeat' first | assumption | trivial | apply And.intro
  · exact hC
  · generalize I.root (I.root (-1 * a * c) 2 + c * t ^ 2) 2 = U at u0 he ⊢
    generalize I.root (I.root (-1 * a * c) 2 + -1 * c * t ^ 2) 2 = V at v0 he ⊢
    generalize I.root (a + c * t ^ 4) 2 = W at w0 he ⊢
    generalize I.root (-1 * c) 2 = S at s0 he ⊢
    rw [mul_assoc (d + e * t ^ 2), he]
    field_simp

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Instance: `a = 1`, `c = -1`, `b = 1`, `d = 1`, `e = 2`, at `x = 1/2`. -/
theorem rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting_holds_complex :
    rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let I := FieldInterpretation.complex
  let L := InterpretationLaws.complex
  let N := InterpretationLawsNearPoint.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hcs t hF => ?_
  simp only [rubi01_02_02_03UnreleasedRule092OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialRewriting, assignmentWithIntegrals, AllIntegrandsDefined] at hcs hF ⊢
  read_rule at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hcs hF ⊢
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
  have den : (d + e * t ^ 2) * I.root (a + b * t ^ 2 + c * t ^ 4) 2 ≠ 0 := by assumption
  have w0 := right_ne_zero_of_mul den
  have d0 := left_ne_zero_of_mul den
  obtain ⟨hu, hv, u0, v0, he⟩ := N.even_quartic_root_factors hc' hd hw w0
  refine ⟨?_, ?_, ?_⟩
  · simp only [ne_eq, mul_eq_zero, not_or, one_mul]
    repeat' first | assumption | trivial | apply And.intro
  · exact hC
  · generalize I.root (b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * t ^ 2) 2 = U at u0 he ⊢
    generalize I.root (-1 * b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + -1 * 2 * c * t ^ 2) 2 = V at v0 he ⊢
    generalize I.root (a + b * t ^ 2 + c * t ^ 4) 2 = W at w0 he ⊢
    generalize I.root (-1 * c) 2 = S at s0 he ⊢
    rw [mul_assoc (d + e * t ^ 2), he]
    field_simp

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Instance: `a = 1`, `c = -1`, `d = 1`, `e = 2`, at `x = 1/2`. -/
theorem rubi01_02_02_03UnreleasedRule093OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting_holds_complex :
    rubi01_02_02_03UnreleasedRule093OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  let I := FieldInterpretation.complex
  let L := InterpretationLaws.complex
  let N := InterpretationLawsNearPoint.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hcs t hF => ?_
  simp only [rubi01_02_02_03UnreleasedRule093OneOverProductOfQuadraticBinomialAndSqrtQuarticBinomialRewriting, assignmentWithIntegrals, AllIntegrandsDefined] at hcs hF ⊢
  read_rule at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at hcs hF ⊢
  have p4 (x : ℂ) : PowerExtension.complex.pow x 4 = x ^ 4 := by simpa using L.pow.pow_int x 4
  simp only [L.pow.pow_two, L.pow.pow_neg_one, p4] at *
  casesm* _ ∧ _
  have hc' : I.lt c 0 := by assumption
  have hneg : I.lt 0 (-1 * c) := by simpa using N.lt_neg _ hc'
  have ha : I.lt 0 a := by assumption
  have hd : I.lt 0 (-1 * a * c) := by
    rw [show -1 * a * c = a * (-1 * c) by ring]
    exact N.lt_mul _ _ ha hneg
  have hD := (N.root_of_pos _ hd).1
  have hC := (N.root_of_pos _ hneg).1
  have s0 := (N.root_of_pos _ (N.root_lt _ hneg)).2
  have hw : I.rootDefined (a + c * t ^ 4) 2 := by assumption
  have den : (d + e * t ^ 2) * I.root (a + c * t ^ 4) 2 ≠ 0 := by assumption
  have w0 := right_ne_zero_of_mul den
  have d0 := left_ne_zero_of_mul den
  obtain ⟨hu, hv, u0, v0, he⟩ := N.even_quartic_binomial_root_factors ha hc' hw w0
  refine ⟨?_, ?_, ?_⟩
  · simp only [ne_eq, mul_eq_zero, not_or, one_mul]
    repeat' first | assumption | trivial | apply And.intro
  · exact hC
  · generalize I.root (I.root (-1 * a * c) 2 + c * t ^ 2) 2 = U at u0 he ⊢
    generalize I.root (I.root (-1 * a * c) 2 + -1 * c * t ^ 2) 2 = V at v0 he ⊢
    generalize I.root (a + c * t ^ 4) 2 = W at w0 he ⊢
    generalize I.root (-1 * c) 2 = S at s0 he ⊢
    rw [mul_assoc (d + e * t ^ 2), he]
    field_simp

end OSR.Rubi
