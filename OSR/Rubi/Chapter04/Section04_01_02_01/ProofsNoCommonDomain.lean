module

public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedLocallyConstantFactor
public import OSR.Toolkit.NoCommonDomain
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsLocallyConstantFactor -- shake: keep (proof discovery)
import OSR.Toolkit.PowersOfSquares

@[expose] public section

/-! # Rubi section 4.1.2.1: rules whose two sides have no common real domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- One root needs a radicand that is not negative, and the other root the opposite radicand. -/
theorem rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting_no_common_real_domain : rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting.NoCommonRealDomain rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rubi04_01_02_01Rule078SqrtSinOverSqrtOfLinearInSinRewriting] at hF hR hI
  simp only [DefinedWithPowers, evalWithPowers, hb, hc, hd, he, hf, hx, List.lookup, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hR hI
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hF hR hI
  grind

/-- One root needs a radicand that is not negative, and the other root the opposite radicand. -/
theorem rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting_no_common_real_domain : rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.NoCommonRealDomain rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rubi04_01_02_01Rule082SqrtOfLinearInSinOverSqrtOfLinearInSinRewriting] at hF hR hI
  simp only [DefinedWithPowers, evalWithPowers, ha, hb, hc, hd, he, hf, hx, List.lookup, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hR hI
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hF hR hI
  grind

/-- One root needs a radicand that is not negative, and the other root the opposite radicand. -/
theorem rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting_no_common_real_domain : rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.NoCommonRealDomain rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting])]; simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting])]; simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting])]; simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting])]; simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting])]; simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting])]; simp [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rubi04_01_02_01Rule087OneOverProductOfSqrtOfLinearInSinAndSqrtSinRewriting] at hF hR hI
  simp only [DefinedWithPowers, evalWithPowers, ha, hb, hd, he, hf, hx, List.lookup, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hR hI
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hF hR hI
  grind

/-- One root needs a radicand that is not negative, and the other root the opposite radicand. -/
theorem rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting_no_common_real_domain : rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting.NoCommonRealDomain rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting])]; simp [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rubi04_01_02_01Rule089OneOverTwoSqrtsOfLinearInSinRewriting] at hF hR hI
  simp only [DefinedWithPowers, evalWithPowers, ha, hb, hc, hd, he, hf, hx, List.lookup, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hR hI
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hF hR hI
  grind

end OSR.Rubi
