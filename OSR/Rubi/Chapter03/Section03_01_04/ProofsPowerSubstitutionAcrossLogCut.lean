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

theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut.heads rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut.heads], fun E _ env hcs t hF => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionAcrossLogCut, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨hm, hmf, hr, hn⟩ := hcs
  subst m n
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have ht := hbb.self_of_nhds
  have hs := K.hasStrictDerivAt ht
  have hd : P.powDefined t (r + -1) := K.defined_of_eq_add_int (-1) ht (by push_cast; ring)
  have hmi : (∃ k : ℤ, r + -1 = k) ∨ I.lt 0 f := hmf.imp (fun ⟨k, hk⟩ => ⟨k, (I.toInt?_eq _ _).1 hk⟩) id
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
  dsimp only [P]; ring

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

end OSR.Rubi
