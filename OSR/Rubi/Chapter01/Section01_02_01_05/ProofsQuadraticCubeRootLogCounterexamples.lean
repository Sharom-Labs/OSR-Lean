module

public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To058
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionRule

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- This rule uses no additional semantic heads. -/
def rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.heads : List HeadSemantics := []

/-- This rule uses no additional semantic heads. -/
def rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.heads : List HeadSemantics := []

/-- At `x = 0`, with `a = 1`, `c = -1`, `d = -3`, `f = -1`, `g = 3`, `h = 1`, the source
is defined near the point, but the first logarithm's argument is `-3`. -/
theorem rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_real :
    ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.heads rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℝ := fun | "a" => 1 | "c" => -1 | "d" => -3 | "f" => -1 | "g" => 3 | "h" => 1 | _ => 0
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have L := InterpretationLaws.realWithHeads E
  have p3 : P.pow 3 (-1) = 3⁻¹ := by
    simpa using L.pow.pow_int (3 : ℝ) (-1)
  have p2 (x : ℝ) : P.pow x 2 = x ^ 2 := L.pow.pow_ofNat x 2
  have hc : ∀ c ∈ rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.conditions, ConditionHoldsWithPowers I P env c := by
    simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, p2, L.pow_neg_one_defined, p3, I, P, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  have hU : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < 1 - x ^ 2 := by
    have hc : ContinuousAt (fun x : ℝ => 1 - x ^ 2) 0 := by fun_prop
    exact continuousAt_const.eventually_lt hc (by norm_num)
  have hV : ∀ᶠ x in 𝓝 (0 : ℝ), -3 - x ^ 2 ≠ 0 :=
    (show ContinuousAt (fun x : ℝ => -3 - x ^ 2) 0 from by fun_prop).eventually_ne (by norm_num)
  have hF : ∀ᶠ x in 𝓝 (0 : ℝ), DefinedWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.body := by
    simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    filter_upwards [hU, hV] with x hu hv
    have d : P.powDefined (1 - x ^ 2) (1 * 3⁻¹) := (real_with_heads_pow_defined_thirds E _).1.mpr hu
    simp only [L.pow_two_defined, L.pow_neg_one_defined, p3, p2, env, true_and, and_true]
    have ea : (1 + -1 * x ^ 2 : ℝ) = 1 - x ^ 2 := by ring
    have eb : (-3 + -1 * x ^ 2 : ℝ) = -3 - x ^ 2 := by ring
    rw [ea, eb]
    have l2 := (L.pow_two_defined x).mpr trivial
    have l3 : (∃ n, I.toInt? (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined 3 (-1) :=
      .inl ⟨-1, toInt?_neg_one I, fun _ => trivial⟩
    exact ⟨⟨⟨l2, l3, .inr d⟩, l2⟩, (L.pow_neg_one_defined _).mpr (mul_ne_zero (L.alg.ne_zero _ _ d) hv)⟩
  have bad := (h.2 E hE env hc 0 hF).1.self_of_nhds
  simp only [rubi01_02_01_05Rule021LinearOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at bad
  read_rule at bad
  have cut : ¬ (FieldInterpretation.real.withHeadInterpretation E).lnDefined (-3) := by
    change ¬ (0 : ℝ) < -3
    norm_num
  exact cut (by simpa [env, L.pow.pow_ofNat] using bad.1.2.1.2)

/-- At `x = 1`, with `a = 0`, `b = 2`, `c = -1`, `d = -4`, `e = 2`, `f = -1`, `g = 2`, `h = 1`, the source
is defined near the point, but the first logarithm's argument is `-3`. -/
theorem rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm_not_holds_real :
    ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.heads rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℝ := fun | "a" => 0 | "b" => 2 | "c" => -1 | "d" => -4 | "e" => 2 | "f" => -1 | "g" => 2 | "h" => 1 | _ => 0
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have L := InterpretationLaws.realWithHeads E
  have p3 : P.pow 3 (-1) = 3⁻¹ := by
    simpa using L.pow.pow_int (3 : ℝ) (-1)
  have p2 (x : ℝ) : P.pow x 2 = x ^ 2 := L.pow.pow_ofNat x 2
  have p36 : (PowerExtension.realWithHeads E).pow 36 (-1) = (36 : ℝ)⁻¹ := by
    simpa using L.pow.pow_int (36 : ℝ) (-1)
  have hc : ∀ c ∈ rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.conditions, ConditionHoldsWithPowers I P env c := by
    simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [env, p2, p36, L.pow_neg_one_defined, p3, I, P, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  have hU : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < 2 * x - x ^ 2 := by
    have hc : ContinuousAt (fun x : ℝ => 2 * x - x ^ 2) 1 := by fun_prop
    exact continuousAt_const.eventually_lt hc (by norm_num)
  have hV : ∀ᶠ x in 𝓝 (1 : ℝ), -4 + 2 * x - x ^ 2 ≠ 0 :=
    (show ContinuousAt (fun x : ℝ => -4 + 2 * x - x ^ 2) 1 from by fun_prop).eventually_ne (by norm_num)
  have hF : ∀ᶠ x in 𝓝 (1 : ℝ), DefinedWithPowers I P (Function.update env "x" x) rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm.body := by
    simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm]
    read_rule
    filter_upwards [hU, hV] with x hu hv
    have d : P.powDefined (2 * x - x ^ 2) (1 * 3⁻¹) := (real_with_heads_pow_defined_thirds E _).1.mpr hu
    simp only [L.pow_two_defined, L.pow_neg_one_defined, p3, p2, env, true_and, and_true]
    have ea : (0 + 2 * x + -1 * x ^ 2 : ℝ) = 2 * x - x ^ 2 := by ring
    have eb : (-4 + 2 * x + -1 * x ^ 2 : ℝ) = -4 + 2 * x - x ^ 2 := by ring
    rw [ea, eb]
    have l2 := (L.pow_two_defined x).mpr trivial
    have l3 : (∃ n, I.toInt? (-1) = some n ∧ (n < 0 → True)) ∨ P.powDefined 3 (-1) :=
      .inl ⟨-1, toInt?_neg_one I, fun _ => trivial⟩
    exact ⟨⟨⟨l2, l3, .inr d⟩, l2⟩, (L.pow_neg_one_defined _).mpr (mul_ne_zero (L.alg.ne_zero _ _ d) hv)⟩
  have bad := (h.2 E hE env hc 1 hF).1.self_of_nhds
  simp only [rubi01_02_01_05Rule053LinearOverProductOfCubeRootOfQuadraticAndQuadraticClosedForm] at bad
  read_rule at bad
  have cut : ¬ (FieldInterpretation.real.withHeadInterpretation E).lnDefined (-3) := by
    change ¬ (0 : ℝ) < -3
    norm_num
  have hb := bad.1.2.1.2
  exact cut (by norm_num [env, L.pow.pow_ofNat] at hb ⊢; exact hb)

end OSR.Rubi
