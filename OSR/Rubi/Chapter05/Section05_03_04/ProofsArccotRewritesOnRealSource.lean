module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedLocallyConstantFactor
import OSR.Rubi.Chapter05.Section05_03_04.ProofsLocallyConstantFactor
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

/-! The real source already forces `d > 0`: its nonzero square root has
radicand `d (1 + c² x²)`. No logarithm of `d` need be tested. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology


private theorem positive_scale_of_nonzero_real_root {c d x : ℝ}
    (h : 0 ≤ d + c ^ 2 * d * x ^ 2) (hne : Real.sqrt (d + c ^ 2 * d * x ^ 2) ≠ 0) :
    0 < d := by
  have h' : 0 < d + c ^ 2 * d * x ^ 2 := lt_of_le_of_ne h fun he =>
    hne (by rw [← he, Real.sqrt_zero])
  rw [show d + c ^ 2 * d * x ^ 2 = d * (1 + (c * x) ^ 2) by ring] at h'
  exact pos_of_mul_pos_left h' (by positivity)

/-- Drop the extra constant-domain test without changing the source or result. -/
def rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewritingOnRealSource : CalculusRule := { rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewriting with
  id := "integration.rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewritingOnRealSource"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:28"
  conditions := rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewriting.conditions.eraseIdx 1 }

noncomputable def rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewritingOnRealSource.heads : List HeadSemantics := rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewriting.heads

theorem rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewritingOnRealSource_holds_real : rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewritingOnRealSource.HoldsForAllExponentsWithHeads rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewritingOnRealSource.heads .real := by
  obtain ⟨hh, hp⟩ := rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewriting_holds_real
  refine ⟨hh, fun E he env hc x hf => ?_⟩
  have hx := hf.self_of_nhds
  have heq := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewritingOnRealSource, rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewriting, List.eraseIdx])
  have heq' := heq.2.2
  change env "e" = env "c" ^ (2 : ℝ) * env "d" at heq'
  rw [Real.rpow_two] at heq'
  have hd : 0 < env "d" := by
    simp only [rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewritingOnRealSource] at hx
    slope_values [rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewriting] at hx
    simp only [show ∀ u, (PowerExtension.realWithHeads E).pow u 2 = u ^ 2 from Real.rpow_two,
      show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u from
        fun _ => and_iff_right intValue_real_two,
      show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).root u 2 = Real.sqrt u from fun _ => rfl,
      (InterpretationLaws.realWithHeads E).pow_neg_one_defined] at hx
    have h : 0 ≤ env "d" + env "c" ^ 2 * env "d" * x ^ 2 := by rw [← heq']; tauto
    have hn : Real.sqrt (env "d" + env "c" ^ 2 * env "d" * x ^ 2) ≠ 0 := by
      rw [← heq']
      tauto
    exact positive_scale_of_nonzero_real_root h hn
  apply hp E he env _ x hf
  intro c hm
  simp only [rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact hc _ (by simp [rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewritingOnRealSource, rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewriting, List.eraseIdx])
  · exact ⟨trivial, hd⟩
  · exact hc _ (by simp [rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewritingOnRealSource, rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewriting, List.eraseIdx])
  · exact hc _ (by simp [rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewritingOnRealSource, rubi05_03_04Rule028PowerOfLinearInArccotOverSqrtQuadraticBinomialRewriting, List.eraseIdx])

/-- Drop the extra constant-domain test without changing the source or result. -/
def rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewritingOnRealSource : CalculusRule := { rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewriting with
  id := "integration.rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewritingOnRealSource"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:96"
  conditions := rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewriting.conditions.eraseIdx 1 }

noncomputable def rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewritingOnRealSource.heads : List HeadSemantics := rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewriting.heads

theorem rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewritingOnRealSource_holds_real : rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewritingOnRealSource.HoldsForAllExponentsWithHeads rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewritingOnRealSource.heads .real := by
  obtain ⟨hh, hp⟩ := rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewriting_holds_real
  refine ⟨hh, fun E he env hc x hf => ?_⟩
  have hx := hf.self_of_nhds
  have heq := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewritingOnRealSource, rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewriting, List.eraseIdx])
  have heq' := heq.2.2
  change env "e" = env "c" ^ (2 : ℝ) * env "d" at heq'
  rw [Real.rpow_two] at heq'
  have hd : 0 < env "d" := by
    simp only [rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewritingOnRealSource] at hx
    slope_values [rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewriting] at hx
    simp only [show ∀ u, (PowerExtension.realWithHeads E).pow u 2 = u ^ 2 from Real.rpow_two,
      show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u from
        fun _ => and_iff_right intValue_real_two,
      show ∀ u, (FieldInterpretation.real.withHeadInterpretation E).root u 2 = Real.sqrt u from fun _ => rfl,
      (InterpretationLaws.realWithHeads E).pow_neg_one_defined] at hx
    have h : 0 ≤ env "d" + env "c" ^ 2 * env "d" * x ^ 2 := by rw [← heq']; tauto
    have hn : Real.sqrt (env "d" + env "c" ^ 2 * env "d" * x ^ 2) ≠ 0 := by
      rw [← heq']
      exact right_ne_zero_of_mul (by tauto : x * Real.sqrt (env "d" + env "e" * x ^ 2) ≠ 0)
    exact positive_scale_of_nonzero_real_root h hn
  apply hp E he env _ x hf
  intro c hm
  simp only [rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewriting, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact hc _ (by simp [rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewritingOnRealSource, rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewriting, List.eraseIdx])
  · exact ⟨trivial, hd⟩
  · exact hc _ (by simp [rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewritingOnRealSource, rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewriting, List.eraseIdx])
  · exact hc _ (by simp [rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewritingOnRealSource, rubi05_03_04Rule096PowerOfLinearInArccotOverProductOfXAndSqrtQuadraticBinomialRewriting, List.eraseIdx])

end OSR.Rubi
