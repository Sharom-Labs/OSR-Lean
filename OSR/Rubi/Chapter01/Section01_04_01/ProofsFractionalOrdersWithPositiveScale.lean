module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Toolkit.ReductionScale
import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Rubi §1.4.1: joining fractional orders under a positive scaling -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem powDefined_of_pos_scaled_root (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (hi : ∀ s, I.lt 0 s → I.lt 0 s⁻¹) {a v : 𝕜} (ha : I.lt 0 a)
    (h : I.rootDefined (a * v) 2) (hv : a * v ≠ 0) (p : 𝕜) : P.powDefined v p := by
  have ha₀ := (L.root_of_pos _ ha).2
  simpa only [inv_mul_cancel_left₀ ha₀] using
    S.scale a⁻¹ (a * v) p (.inr (hi _ ha)) (inv_ne_zero ha₀) (L.root_pow _ _ h hv)

/-- The original result with a positive scale, without requiring an integral sum of orders. -/
def rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale : CalculusRule := { rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting with
  id := "integration.rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale"
  conditions := [.gt (.var "a") (.int 0),
    .nint (.var "m"),
    .int (.app2 .add (.var "n") (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))))] }

theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (S : PositiveScaleLaws I P) (hi : ∀ s, I.lt 0 s → I.lt 0 s⁻¹)
    (root_of_noninteger : ∀ v p, P.powDefined v p → (¬∃ k : ℤ, p = k) → I.rootDefined v 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.conditions rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.body rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.result rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale, rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "v" = v, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨ha, hmni, k, hk⟩ := hc
  obtain ⟨hm, hn⟩ := hF
  have hav := L.pow.ne_zero _ _ hm
  have hbv := L.pow.ne_zero _ _ hn
  have hra := root_of_noninteger _ _ hm hmni
  have hrb : I.rootDefined (b*v) 2 :=
    L.root_of_half _ _ (k+1) hn (by push_cast; linear_combination hk)
  have hv := powDefined_of_pos_scaled_root L S hi ha hra hav
  have hroot := L.root_ne_zero hrb hbv
  have hav₁ := L.root_pow _ (m-2⁻¹) hra hav
  have hav₂ := L.root_pow _ (2:𝕜)⁻¹ hra hav
  obtain ⟨hd, ha_eq⟩ := L.alg.mul_base a v (m-2⁻¹) (.inr ha) hav₁ (hv _)
  have ha_prod := (L.alg.add _ _ _ hav₁ hav₂).2
  rw [sub_add_cancel, L.pow_half _ hav, ha_eq] at ha_prod
  have hb_eq : n + (2:𝕜)⁻¹ = (↑(k+1) : 𝕜) := by push_cast; linear_combination hk
  have hb_prod := (L.alg.add _ _ _ hn (L.root_pow _ (2:𝕜)⁻¹ hrb hbv)).2
  rw [L.pow_half _ hbv] at hb_prod
  have hsplit : P.pow (b*v) (n+2⁻¹) = P.pow b (n+2⁻¹) * P.pow v (n+2⁻¹) := by
    rw [hb_eq]; simp only [L.pow.pow_int, mul_zpow]
  have hb_prod' : P.pow b (n+2⁻¹) * P.pow v (n+2⁻¹) = P.pow (b*v) n * I.root (b*v) 2 :=
    hsplit.symm.trans hb_prod
  have hv_prod := (L.alg.add v (m-2⁻¹) (n+2⁻¹) (hv _) (hv _)).2
  rw [show m-2⁻¹+(n+2⁻¹)=m+n by ring] at hv_prod
  have hb_def : P.powDefined b (n+2⁻¹) := hb_eq ▸ L.pow.int_defined _ (k+1) (left_ne_zero_of_mul hbv)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg]
  refine ⟨hv _, ⟨⟨⟨hd, hb_def⟩, hra⟩, hrb, hroot⟩, ?_⟩
  rw [ha_prod, hv_prod]
  calc
    _ = (P.pow a (m-2⁻¹) * P.pow v (m-2⁻¹) * I.root (a*v) 2) *
        (P.pow b (n+2⁻¹) * P.pow v (n+2⁻¹)) * u * (I.root (b*v) 2)⁻¹ := by ring
    _ = (P.pow a (m-2⁻¹) * P.pow v (m-2⁻¹) * I.root (a*v) 2 * P.pow (b*v) n * u) *
        (I.root (b*v) 2 * (I.root (b*v) 2)⁻¹) := by rw [hb_prod']; ring
    _ = _ := by rw [mul_inv_cancel₀ hroot, mul_one]; ring

theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale_holds_real : rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.HoldsForAllExponents .real :=
  rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale_holds_of_laws InterpretationLaws.real PositiveScaleLaws.real
    inv_pos_real root_defined_of_pow_defined_of_not_int_real

theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale_holds_off_all_cuts : rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale_holds_of_laws InterpretationLaws.complex PositiveScaleLaws.complex
    inv_pos_complex root_defined_of_pow_defined_of_not_int_complex

open OSR.Calculus in
/-- `rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.withConstantsOffCut with id := "integration.rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut" }

/-- The heads of `rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut`. -/
noncomputable def rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi01_04_01Rule037FunctionTimesTwoFunctionPowersRewritingWithPositiveScale_holds_off_all_cuts

/-- The original result with a positive scale, without requiring an integral sum of orders. -/
def rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale : CalculusRule := { rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting with
  id := "integration.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale"
  conditions := [.gt (.var "a") (.int 0),
    .nint (.var "m")] }

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (S : PositiveScaleLaws I P) (hi : ∀ s, I.lt 0 s → I.lt 0 s⁻¹)
    (root_of_noninteger : ∀ v p, P.powDefined v p → (¬∃ k : ℤ, p = k) → I.rootDefined v 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.conditions rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.body rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.result rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale, rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "v" = v, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨ha, hmni⟩ := hc
  obtain ⟨hm, hn⟩ := hF
  have haV := L.pow.ne_zero _ _ hm
  have hr := root_of_noninteger _ _ hm hmni
  have hv := powDefined_of_pos_scaled_root L S hi ha hr haV
  have hs := L.root_pow _ (m+n) hr haV
  have hn' := L.root_pow _ n hr haV
  obtain ⟨hd, he⟩ := L.alg.mul_base a v (m+n) (.inr ha) hs (hv _)
  have hrw := (L.alg.add _ _ _ hm hn').2
  have hₙ := L.alg.ne_zero _ _ hn'
  refine ⟨hv _, ⟨⟨hd, hn⟩, hn', hₙ⟩, ?_⟩
  have hprod : P.pow a (m+n) * P.pow v (m+n) = P.pow (a*v) m * P.pow (a*v) n := he.symm.trans hrw
  calc
    _ = P.pow a (m+n) * P.pow v (m+n) * (u * P.pow (b*v) n * (P.pow (a*v) n)⁻¹) := by ring
    _ = _ := by rw [hprod]; field_simp

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale_holds_real : rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.HoldsForAllExponents .real :=
  rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale_holds_of_laws InterpretationLaws.real PositiveScaleLaws.real
    inv_pos_real root_defined_of_pow_defined_of_not_int_real

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale_holds_off_all_cuts : rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale_holds_of_laws InterpretationLaws.complex PositiveScaleLaws.complex
    inv_pos_complex root_defined_of_pow_defined_of_not_int_complex

open OSR.Calculus in
/-- `rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale.withConstantsOffCut with id := "integration.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut" }

/-- The heads of `rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut`. -/
noncomputable def rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScaleWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi01_04_01Rule039FunctionTimesTwoFunctionPowersRewritingWithPositiveScale_holds_off_all_cuts

end OSR.Rubi
