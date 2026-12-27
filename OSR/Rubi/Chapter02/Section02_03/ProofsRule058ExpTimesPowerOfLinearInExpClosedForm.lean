module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules058To068
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md)

`∫ G^(h (f + g x)) (a + b F^(e (c + d x)))^p dx` for `a > 0`, with
`₂F₁(-p, B; B + 1; -b F^(e (c + d x))/a)` and `B = g h log G/(d e log F)`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) :
    AntiderivativeHoldsForAllExponents I P "x" rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate.conditions rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate.body rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "G" = G, env "h" = h, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "F" = Fb, env "e" = e, env "c" = c, env "d" = d, env "p" = p at *
  have hp : ∀ k : ℤ, p ≠ k := by tauto
  have ha : I.lt 0 a := by
    rcases hcs.1 with ⟨k, hk⟩ | h
    · exact absurd hk (hp k)
    · exact h
  have hB : ∀ k : ℤ, g * h * I.ln G * ((I.ln Fb)⁻¹ * (e⁻¹ * d⁻¹)) ≠ k := by tauto
  have lG : I.lnDefined G := by tauto
  have lF : I.lnDefined Fb := by tauto
  have hB0 : g * h * I.ln G * ((I.ln Fb)⁻¹ * (e⁻¹ * d⁻¹)) ≠ 0 := by simpa using hB 0
  have hg : g ≠ 0 := by tauto
  have hh : h ≠ 0 := by tauto
  have he : e ≠ 0 := by tauto
  have hd : d ≠ 0 := by tauto
  have nG : I.ln G ≠ 0 := fun h => hB0 (by rw [h]; simp)
  have nF : I.ln Fb ≠ 0 := fun h => hB0 (by rw [h]; simp)
  have hB' := Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast hB
  have ha0 := (H.inv_pos a ha).2
  simp only [mul_right_comm b a⁻¹]
  obtain ⟨hF1, hF3, hF2⟩ := hF
  have p2 := hF2.self_of_nhds
  refine ⟨⟨⟨⟨(H.split A ha p2).2.1, hF1⟩, lG, .inl ⟨⟨hg, hh⟩, nG⟩⟩,
    ⟨⟨lG, lF, .inl ⟨⟨hd, he⟩, nF⟩⟩, .inl ha0, hF3⟩,
    hF2.mono fun v hv => (H.binomial_domain_and_pow_eq A ha hp hB' rfl hv).1⟩, ?_⟩
  have ex : ∀ (X q r s : 𝕜), I.lnDefined X → HasDerivAt (fun v => P.pow X (q * (r + s * v)))
      (P.pow X (q * (r + s * t)) * I.ln X * (q * s)) t := fun X q r s hX =>
    (A.const_base X _ hX).comp t (by
      simpa using (((hasDerivAt_id' t).const_mul s).const_add r).const_mul q)
  have h := (H.hasDerivAt_binomial_power_antiderivative A (w := fun v => P.pow Fb (e * (c + d * v)))
    (y := fun v => P.pow G (h * (f + g * v))) (ρ := I.ln Fb * (e * d)) ha hp hB' rfl p2
    ((ex Fb e c d lF).congr_deriv (by ring))
    ((ex G h f g lG).congr_deriv (by field_simp))).mul_const ((I.ln G)⁻¹ * (h⁻¹ * g⁻¹))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by ring)
  field_simp

theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate.heads rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate.heads, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads]) hE)⟩

theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate.heads rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate .complex :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormNondegenerate.heads, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads]) hE)⟩

end

end OSR.Rubi
