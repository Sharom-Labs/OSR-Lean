module

public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedLocallyConstantFactor
public import OSR.Toolkit.NoCommonDomain
import OSR.Rubi.Chapter04.Section04_01_03_01.ProofsLocallyConstantFactor -- shake: keep (proof discovery)
import OSR.Toolkit.PowersOfSquares

@[expose] public section

/-! # Rubi section 4.1.3.1: rules whose two sides have no common real domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- One root needs a radicand that is not negative, and the other root the opposite radicand. -/
theorem rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting_no_common_real_domain : rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting.NoCommonRealDomain rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have hA : w "A" = env "A" := by rw [hw "A" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hB : w "B" = env "B" := by rw [hw "B" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rubi04_01_03_01Rule030LinearInSinOverProductOfSinToThreeHalvesAndSqrtOfLinearInSinRewriting] at hF hR hI
  simp only [DefinedWithPowers, evalWithPowers, hA, hB, hb, hc, hd, he, hf, hx, List.lookup, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hR hI
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hF hR hI
  grind

/-- One root needs a radicand that is not negative, and the other root the opposite radicand. -/
theorem rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting_no_common_real_domain : rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting.NoCommonRealDomain rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, hR, hI⟩ := hO
  have hA : w "A" = env "A" := by rw [hw "A" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hB : w "B" = env "B" := by rw [hw "B" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hd : w "d" = env "d" := by rw [hw "d" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have he : w "e" = env "e" := by rw [hw "e" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hf : w "f" = env "f" := by rw [hw "f" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting])]; simp [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting]
  have hI := hI _ (List.mem_singleton_self _)
  simp only [rubi04_01_03_01Rule032ThreePowersOfLinearInSinRewriting] at hF hR hI
  simp only [DefinedWithPowers, evalWithPowers, hA, hB, ha, hb, hc, hd, he, hf, hx, List.lookup, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hR hI
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hF hR hI
  grind

end OSR.Rubi
