module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_03_02.Lemmas.Provenance -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRule012XPowerTimesTrinomialPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRule013XPowerTimesTrinomialPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRule014XPowerTimesTrinomialPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRule017XPowerTimesTrinomialPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRule018XPowerTimesTrinomialPowerReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRule022XPowerOverTrinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRules005To008OfXPowerAndTrinomialPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRules015To016OfXPowerAndTrinomialPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRules019To020OfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRules023To025OfXPowerAndTrinomialByExpansion -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRules026To027OfXPower -- shake: keep (proof discovery)
import OSR.Toolkit.PowerWeight

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.2: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution.result rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution.integrals
        rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hn₂ := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hn := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hm := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 4) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at hn₂ hn hm
  refine ⟨fun _ => -1, fun v => v⁻¹, fun v hF => ?_⟩
  simp only [rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  obtain ⟨k, hm⟩ := hm
  obtain ⟨j, hn⟩ := hn
  have i1 : (2 : 𝕂) * j = ((2 * j : ℤ) : 𝕂) := by push_cast; rfl
  have i2 : -(j : 𝕂) = ((-j : ℤ) : 𝕂) := by push_cast; rfl
  have i3 : -((2 * j : ℤ) : 𝕂) = ((-(2 * j) : ℤ) : 𝕂) := by push_cast; rfl
  have i4 : (k : 𝕂) + 2 = ((k + 2 : ℤ) : 𝕂) := by push_cast; rfl
  simp only [hn₂, hn, hm] at hF ⊢
  simp only [i1, i2, i3, i4, L.pow.pow_int] at hF ⊢
  obtain ⟨k₁, -, k₄⟩ := hF
  have hv := L.pow.ne_zero _ _ k₁
  have hi := inv_ne_zero hv
  simp only [inv_zpow, zpow_neg, inv_inv]
  refine ⟨hasDerivAt_const _ _, hv, ⟨⟨⟨L.pow.int_defined _ _ hi, L.pow.int_defined _ _ hi⟩, k₄⟩,
    L.pow.int_defined _ _ hi, inv_ne_zero (zpow_ne_zero _ hv)⟩, _, hasStrictDerivAt_inv hv,
    neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 hv)), ?_⟩
  rw [zpow_add₀ hv, zpow_ofNat]
  field_simp

theorem rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution_holds_real : rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution_holds_complex : rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_02Rule027XPowerTimesTrinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
