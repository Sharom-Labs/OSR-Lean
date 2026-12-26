module

public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
import Mathlib.Tactic.TypeStar
import OSR.Toolkit.IntegerLiterals

@[expose] public section

/-! # Splitting the logarithm in 3.3 #15 without a relation to the denominator -/

namespace OSR.Rubi

open OSR OSR.Calculus Filter Topology

/-- The denominator `f + g x²` is unchanged by splitting the logarithm, so
its coefficients need not be related to those of `d + e x`. -/
def rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation : CalculusRule :=
  { rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion with
    id := "integration.rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation"
    conditions := [.gt (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.int 0)]
    description := "Split the logarithm over an independent quadratic denominator" }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.3 #15**, in an interpretation whose logarithm adds when the first
factor is positive. -/
theorem rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hpos : ∀ p : 𝕜, I.lt 0 p → p ≠ 0 ∧ I.lnDefined p)
    (hsplit : ∀ p q : 𝕜, I.lt 0 p → I.lnDefined (p * q) →
      I.lnDefined q ∧ I.ln (p * q) = I.ln p + I.ln q) :
    ReductionHolds I "x" rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation.conditions rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation.body rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation.result
      rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1))))
    (.int 0)) (by simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation])
  obtain ⟨hpd, -, hlt⟩ := hgt
  simp [Defined, eval, Toolkit.toInt_neg_one] at hpd hlt
  have hd : env "d" ≠ 0 := hpd.2
  have hP := hpos _ hlt
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation.body →
      env "d" + env "e" * w ≠ 0 ∧ I.lnDefined (env "c" * (env "d" + env "e" * w)⁻¹) ∧
        env "f" + env "g" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation, rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have h2 : (2 : 𝕜) ≠ 0 := hpd.1
  have key : ∀ w, env "d" + env "e" * w ≠ 0 → env "c" * (env "d" + env "e" * w)⁻¹ =
      env "c" * ((env "d")⁻¹ * 2⁻¹) * (2 * env "d" * (env "d" + env "e" * w)⁻¹) := by
    intro w hw
    field_simp
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation, rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    have hq := (hsplit _ _ hlt (by rw [← key w h1]; exact h2)).1
    rcases hi with rfl | rfl <;> simp [Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, h1, h3, hd]
    exact hq
  · exact Eventually.of_forall fun _ => by
      simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation, rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd, hP.2]
      exact h2
  · simp only [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation, rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation.integrals.map (·.1)) Φ "x" w)
        rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation.result) = fun w =>
          (env "a" + env "b" * I.ln (env "c" * ((env "d")⁻¹ * 2⁻¹))) * Φ "I1" w +
            env "b" * Φ "I2" w := by
      funext w
      simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation, rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    obtain ⟨h1, h2, h3⟩ := hD t hF.self_of_nhds
    have hs := hsplit _ _ hlt (by rw [← key t h1]; exact h2)
    simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation, rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [key t h1, hs.2]
    ring

theorem rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation_holds_real_integer_exponents : rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation.Holds .real := by
  refine rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation_holds_of_laws_integer_exponents FieldInterpretation.real (fun p hp => ?_) (fun p q hp hpq => ?_)
  · simp only [FieldInterpretation.real] at hp ⊢
    exact ⟨hp.ne', hp⟩
  · simp only [FieldInterpretation.real] at hp hpq ⊢
    have hq : 0 < q := pos_of_mul_pos_right hpq hp.le
    exact ⟨hq, Real.log_mul hp.ne' hq.ne'⟩

theorem rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation_holds_complex_integer_exponents : rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation.Holds .complex := by
  refine rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation_holds_of_laws_integer_exponents FieldInterpretation.complex (fun p hp => ?_) (fun p q hp hpq => ?_)
  · simp only [FieldInterpretation.complex] at hp ⊢
    obtain ⟨-, him, hre⟩ := hp
    have hp0 : p ≠ 0 := fun h => by simp [h] at hre
    exact ⟨hp0, hp0⟩
  · simp only [FieldInterpretation.complex] at hp hpq ⊢
    obtain ⟨-, him, hre⟩ := hp
    simp only [Complex.zero_re] at hre
    have hpr : p = ((p.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    have hq : q ≠ 0 := right_ne_zero_of_mul hpq
    refine ⟨hq, ?_⟩
    rw [hpr, Complex.log_ofReal_mul hre hq, Complex.ofReal_log hre.le]


private def splitSample (K : Type*) [OfNat K 1] [OfNat K 2] : String → K
  | "c" => 2
  | _ => 1

/-- For `c = 2` and the other parameters 1, the log split has a value at
`x = 1`, but `e² f + d² g = 2`, not 0. -/
private theorem log_split_applies_real :
    let I := FieldInterpretation.real
    let env := splitSample ℝ
    let r := rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation
    (∀ c ∈ r.conditions, c.Holds I env) ∧ Defined I env r.body ∧
      ¬ (rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.conditions.head!).Holds I env := by
  norm_num [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation, rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, Condition.Holds, Defined, eval,
    FieldInterpretation.real, splitSample, Toolkit.toInt_neg_one, Toolkit.toInt_two,
    Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]

private theorem log_split_applies_complex :
    let I := FieldInterpretation.complex
    let env := splitSample ℂ
    let r := rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation
    (∀ c ∈ r.conditions, c.Holds I env) ∧ Defined I env r.body ∧
      ¬ (rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.conditions.head!).Holds I env := by
  norm_num [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansionWithoutDenominatorRelation, rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, Condition.Holds, Defined, eval,
    FieldInterpretation.complex, splitSample, Toolkit.toInt_neg_one, Toolkit.toInt_two,
    Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]

end OSR.Rubi
