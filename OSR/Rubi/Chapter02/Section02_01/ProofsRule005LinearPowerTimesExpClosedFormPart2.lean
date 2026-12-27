module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter02.Section02_01.StatedRules004To007
public import OSR.Rubi.Chapter08.Section08_06.Lemmas
public import OSR.Rubi.Chapter08.Section08_06.LemmasGammaAndIncompleteGammaPowers
public import OSR.Toolkit.ExponentialBase
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IncompleteGammaPowers
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.1: proofs (core v2 layout, docs/core-v2.md)

Exponentials times a power of a linear term: `ExpIntegralEi` and the incomplete gamma function. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Ei : 𝕜 → 𝕜} {DE : Set 𝕜} {Γ₂ : 𝕜 → 𝕜 → 𝕜} {DG : 𝕜 → Set 𝕜}

/-- RUBI 2.1 #4 with the added condition, in any interpretation with these laws. -/
theorem rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) (B : ExponentialBaseLaws I
    P) (gc : Section08_06.IncompleteGammaDerivativeLaws I Γ₂ DG) (gp : Section08_06.IncompleteGammaPowerLaws I P Γ₂ DG)
    (hDG : ∀ k : ℤ, I.lt 0 (k : 𝕜) → ∀ z, z ∈ DG k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate.conditions rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate.body
        rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gc.head,
    gc.dom, I.toInt?_eq, K.pow_neg_one] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "F" = F, env "g" = g, env "e" = e, env "f" =
      f at *
  obtain ⟨⟨k, rfl⟩, hd, -, hg, hf, h1, hk⟩ := hcs
  obtain ⟨hF1, hF2⟩ := hF
  obtain ⟨hl, hX⟩ := B.lnDefined_of_exponent_deriv_ne_zero ((hasDerivAt_const_add_const_mul_id e f t).const_mul g) (mul_ne_zero hg hf) hF2
  have hL := B.ln_ne _ hl h1
  have hu0 := K.ne_zero _ _ hF1.self_of_nhds
  have hD : ∀ z, z ∈ DG ((k : 𝕜) + 1) := fun z => gc.add_one _ _ (hDG k hk z)
  have e2 : (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have hA := (hX (g * (e + -(c * f * d⁻¹)))).1
  have hi : ∀ u : 𝕜, u ≠ 0 → P.powDefined u ((k : 𝕜) + 1) := fun u h => e2 ▸ K.int_defined u _ h
  have hi' : ∀ u : 𝕜, u ≠ 0 → ¬P.pow u ((k : 𝕜) + 1) = 0 := fun u h => by
    rw [e2, K.pow_int]
    exact zpow_ne_zero _ h
  have h2 := K.int_defined (-d) k (neg_ne_zero.2 hd)
  refine ⟨⟨⟨⟨h2, .inl hd, hA⟩, ⟨⟨hi _ hf, hi _ hg⟩, hl, hi _ hL⟩,
    .inl ⟨⟨hi' _ hf, hi' _ hg⟩, hi' _ hL⟩⟩, ⟨hl, .inl hd⟩, .of_forall fun x => hD _⟩, ?_⟩
  have hz : -(f * g * I.ln F * d⁻¹ * (c + d * t)) = f * g * I.ln F * (c + d * t) * (-d)⁻¹ := by
    rw [inv_neg]
    ring
  have hz0 : -(f * g * I.ln F * d⁻¹ * (c + d * t)) ≠ 0 := by simp [hf, hg, hL, hd, hu0]
  have H := (gp.deriv _ _ (hD _) hz0).2.comp t
    (((hasDerivAt_const_add_const_mul_id c d t).const_mul (f * g * I.ln F * d⁻¹)).fun_neg)
  refine (H.const_mul _).congr_deriv ?_
  have hE : I.exp (I.ln F * (g * (e + f * t))) = I.exp (I.ln F * (g * (e + -(c * f * d⁻¹)))) *
      I.exp (- -(f * g * I.ln F * d⁻¹ * (c + d * t))) := by
    rw [← C.exp_add]
    congr 1
    field_simp
    ring
  rw [(hX _).2, (hX _).2, hE, add_neg_cancel_right, e2]
  simp only [K.pow_int]
  rw [hz, mul_zpow (f * g * I.ln F * (c + d * t)), inv_zpow, mul_zpow, mul_zpow, mul_zpow,
    zpow_add_one₀ hf, zpow_add_one₀ hg, zpow_add_one₀ hL]
  have p1 := zpow_ne_zero k (neg_ne_zero.2 hd)
  have p2 := zpow_ne_zero k hf
  have p3 := zpow_ne_zero k hg
  have p4 := zpow_ne_zero k hL
  field_simp

/-- RUBI 2.1 #4 with the added condition, over ℝ. -/
theorem rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate.heads
    rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate.heads, rubi02_01Rule005LinearPowerTimesExpClosedForm.heads, Heads.incompleteGamma],
    fun E hE => rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (ExponentialBaseLaws.real
        E)
      (Section08_06.IncompleteGammaDerivativeLaws.real (hE.of_single_head (by simp [rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate.heads, rubi02_01Rule005LinearPowerTimesExpClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.real E) mem_realIncompleteGammaDomain_of_pos_int⟩

/-- RUBI 2.1 #4 with the added condition, over ℂ. -/
theorem rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate.heads
    rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate.heads, rubi02_01Rule005LinearPowerTimesExpClosedForm.heads, Heads.incompleteGamma],
    fun E hE => rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E)
        (ExponentialBaseLaws.complex E)
      (Section08_06.IncompleteGammaDerivativeLaws.complex (hE.of_single_head (by simp [rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate.heads,
          rubi02_01Rule005LinearPowerTimesExpClosedForm.heads])))
      (Section08_06.IncompleteGammaPowerLaws.complex E) (fun k h => mem_incompleteGammaDomain_of_pos_int k h.2.2)⟩

open OSR.Calculus in
/-- `rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerateWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate.withConstantsOffCut with id := "integration.rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerateWithConstantsOffCut" }

/-- The heads of `rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerateWithConstantsOffCut`. -/
noncomputable def rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerateWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate.heads

theorem rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerateWithConstantsOffCut_holds_complex : OSR.Rubi.rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerateWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerateWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate.heads, rubi02_01Rule005LinearPowerTimesExpClosedForm.heads] <;> decide) rubi02_01Rule005LinearPowerTimesExpClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi
