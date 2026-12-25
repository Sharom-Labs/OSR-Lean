module

public import OSR.Rubi.C4.S4_1_2_3.Proofs1
public import OSR.Rubi.C4.S4_1_2_3.Stated
public import OSR.Toolkit.ConjugateRadicands
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.2.3: a locally constant factor with the radicands a ± b s -/

namespace OSR.Rubi.S4_1_2_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule19_source_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule19_source.conditions rule19_source.body rule19_source.result rule19_source.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rule19_source, Statements.Helpers.integrationRecovered_mul, Statements.Helpers.integrationRecovered_add, Statements.Helpers.integrationRecovered_pow, Statements.Helpers.integrationRecovered_root, Statements.Helpers.integrationRecovered_v, Statements.Helpers.integrationRecovered_z] at hc hF ⊢
  slope_values [rule19_source] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h3, h2, h4⟩ := hc
  have h1 : b * c + a * d = 0 := (mul_eq_zero.1 (show (b * c + -1 * a * d) * (b * c + a * d) = 0 by
    linear_combination d ^ 2 * -1 * h2 + b ^ 2 * h4)).resolve_left h3
  obtain ⟨⟨hA, hC⟩, h0⟩ := hF
  obtain ⟨h5, C0⟩ := mul_ne_zero_iff.1 h0
  obtain ⟨s0, A0⟩ := mul_ne_zero_iff.1 h5
  have q := L.fn.sq (e + f * x)
  have rA := L.of_root_ne hA A0
  have rC := L.of_root_ne hC C0
  obtain ⟨c0, -, -⟩ := conjugate_sine_radicands h1 h2 q rA rC
  refine ⟨mul_ne_zero c0 s0, ⟨c0, ⟨rA, hA⟩, rC, hC⟩, conjugate_sine_slope h1 h2 q rA rC, ?_⟩
  field_simp

theorem rule19_source_fractional_complex : rule19_source.HoldsF .complex := rule19_source_linear Laws.complex

end OSR.Rubi.S4_1_2_3
