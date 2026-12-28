module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
public import OSR.Toolkit.IntegralCutPointInstances
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # A power substitution carrying a logarithm without differentiating it -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The inverse function theorem transports the domain of the residual integrand.
There is no need to differentiate the logarithm, regardless of its outer order. -/
def rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut : CalculusRule :=
  { rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut"
    conditions := [.eq (.var "m") (.app2 .add (.var "r") (.int (-1))),
      .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
      .eq (.var "r") (.var "n"), .ne (.var "n") (.int 0)]
    offCutComplex := [] }

noncomputable def rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut.heads : List HeadSemantics := []

/-- On the real domain the admissibility of the split scale follows from the source. -/
def rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionWithWrittenDivisor : CalculusRule :=
  { rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut with
    id := "integration.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionWithWrittenDivisor"
    legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:3"
    conditions := [.eq (.var "m") (.app2 .add (.var "r") (.int (-1))),
      .eq (.var "r") (.var "n"), .ne (.var "n") (.int 0)] }

private theorem power_substitution_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (cs : List Condition) (hguards : ∀ env, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
      env "m" = env "r" + -1 ∧ env "r" = env "n" ∧ env "n" ≠ 0 ∧
        ∀ t, P.powDefined (env "f" * t) (env "m") → P.powDefined t (env "m") →
          (∃ k : ℤ, env "m" = k) ∨ I.lt 0 (env "f")) :
    let R := rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut
    SubstitutionHoldsForAllExponents I P "x" cs R.body R.result R.integrals R.substs := by
  dsimp only
  intro env hcs t hF
  have hg := hguards env hcs
  clear hcs hguards
  simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨hm, hr, hn, hmf⟩ := hg
  subst m n
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have ht := hbb.self_of_nhds
  have hs := K.hasStrictDerivAt ht
  rw [sub_eq_add_neg] at hs
  have hd : P.powDefined t (r + -1) := K.defined_of_eq_add_int (-1) ht (by push_cast; ring)
  have hmi := hmf t hba.self_of_nhds hd
  obtain ⟨hf, heq⟩ := A.mul_base f t (r + -1) hmi hba.self_of_nhds hd
  have hnz := mul_ne_zero hn (A.ne_zero _ _ hd)
  have hmap := hs.map_nhds_eq hnz
  have hu : ∀ᶠ u in 𝓝 (P.pow t r), P.powDefined (d + e * u) q ∧ I.lnDefined (c * u) ∧ P.powDefined (a + b * I.ln (c * u)) p := by
    rw [← hmap]
    exact hbc.and (hbe.and hbf)
  refine ⟨⟨hbb, hu.mono (fun _ h => h.1), hu.mono (fun _ h => h.2.1), hu.mono (fun _ h => h.2.2)⟩,
    fun Φ hΦ => ⟨⟨hf, .inl hn⟩, ?_⟩⟩
  refine ((hΦ.comp t hs.hasDerivAt).const_mul (P.pow f (r + -1) * r⁻¹)).congr_deriv ?_
  rw [heq]
  field_simp

theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionWithWrittenDivisor_holds_real :
    rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionWithWrittenDivisor.HoldsForAllExponents .real :=
  power_substitution_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real _ fun env h => by
    simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionWithWrittenDivisor, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    refine ⟨h.1, h.2.1, h.2.2, fun t hft ht => ?_⟩
    change 0 < env "f" * t ∨ env "f" * t ≠ 0 ∧ ∃ k : ℤ, env "m" = k at hft
    change 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, env "m" = k at ht
    rcases hft with hft | hft
    · rcases ht with ht | ht
      · exact Or.inr (pos_of_mul_pos_left hft ht.le)
      · exact Or.inl ht.2
    · exact Or.inl hft.2

theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut_holds_complex :
    rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut.HoldsForAllExponentsWithHeads rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut.heads], fun E _ =>
    power_substitution_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) _ fun env h => by
      simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
      exact ⟨h.1, h.2.2.1, h.2.2.2, fun _ _ _ => h.2.1.imp
        (fun ⟨k, hk⟩ => ⟨k, ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk⟩) id⟩⟩

def powerSubstitutionCutSample (s : String) : ℂ :=
  if s = "c" then -1 else if s = "m" ∨ s = "b" then 0 else 1

theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut_instance :
    IntegralCutPointInstance rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.offCutComplex[0]! powerSubstitutionCutSample 1 := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution]
    norm_num [powerSubstitutionCutSample]
  · have h : ∀ᶠ x : ℂ in 𝓝 1, 0 < x.re :=
      Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (by norm_num : 0 < (1 : ℂ).re))
    filter_upwards [h] with x hx
    have hx0 := Complex.slitPlane_ne_zero (Or.inl hx : x ∈ Complex.slitPlane)
    have hy : 0 < 1 + x.re := add_pos zero_lt_one hx
    integral_cut_point_values [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution]
    norm_num [powerSubstitutionCutSample]
    tauto
  · integral_cut_point_values [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution]
    norm_num [powerSubstitutionCutSample]

/-- The real substitution is valid for a negative fractional logarithm order. -/
noncomputable def realPowerSubstitutionSample (s : String) : ℝ :=
  if s = "p" then -(1 / 2) else if s = "m" ∨ s = "b" then 0 else 1

theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionWithWrittenDivisor_instance :
    (∀ c ∈ rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionWithWrittenDivisor.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real realPowerSubstitutionSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update realPowerSubstitutionSample "x" x) rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionWithWrittenDivisor.body := by
  constructor
  · intro c hc
    simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionWithWrittenDivisor] at hc
    rcases hc with rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, realPowerSubstitutionSample]
  · filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
    change 0 < x at hx
    have h₁ : 0 < 1 + x := by linarith
    norm_num [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionWithWrittenDivisor, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution, DefinedWithPowers,
      evalWithPowers, PowerExtension.real, FieldInterpretation.real, realPowerSubstitutionSample,
      Real.rpow_one, hx, h₁]

end OSR.Rubi
