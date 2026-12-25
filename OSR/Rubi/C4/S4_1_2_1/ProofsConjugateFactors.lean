module

public import OSR.Rubi.C4.S4_1_2_1.Proofs1
public import OSR.Rubi.C4.S4_1_2_1.Stated
public import OSR.Toolkit.ConjugateRadicands
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.LocallyConstantSlope
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Statements
public import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.2.1: a locally constant factor with the radicands a ± b s -/

namespace OSR.Rubi.S4_1_2_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule8_source_linear {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) :
    AntiderivRecHoldsF I P "x" rule8_source.conditions rule8_source.body rule8_source.result rule8_source.integrals := by
  refine L.slope_rule _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  simp only [rule8_source, Statements.Helpers.integrationRecovered_mul, Statements.Helpers.integrationRecovered_add, Statements.Helpers.integrationRecovered_pow, Statements.Helpers.integrationRecovered_root, Statements.Helpers.integrationRecovered_v, Statements.Helpers.integrationRecovered_z] at hc hF ⊢
  slope_values [rule8_source] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨⟨hA, hC⟩, h0⟩ := hF
  obtain ⟨A0, C0⟩ := mul_ne_zero_iff.1 h0
  have q := L.fn.sq (e + f * x)
  have rA := L.of_root_ne hA A0
  have rC := L.of_root_ne hC C0
  obtain ⟨c0, -, -⟩ := conjugate_sine_radicands h1 h2 q rA rC
  refine ⟨c0, ⟨c0, ⟨rA, hA⟩, rC, hC⟩, conjugate_sine_slope h1 h2 q rA rC, ?_⟩
  field_simp

theorem rule8_source_fractional_complex : rule8_source.HoldsF .complex := rule8_source_linear Laws.complex

end OSR.Rubi.S4_1_2_1
