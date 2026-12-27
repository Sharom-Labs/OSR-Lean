module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Toolkit.ReductionScale
import OSR.Toolkit.PowerSplit

@[expose] public section
noncomputable section

/-! # Rubi §1.4.1: joining powers of proportional bases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem join_scaled_powers (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (hi : ∀ s, I.lt 0 s → I.lt 0 s⁻¹) {s v m n : 𝕜}
    (hs : (∃ k : ℤ, m = k) ∨ I.lt 0 s) (hs₀ : s ≠ 0)
    (hm : P.powDefined (s * v) m) (hn : P.powDefined v n) :
    P.powDefined s m ∧ P.powDefined v (m + n) ∧
      P.pow (s * v) m * P.pow v n = P.pow s m * P.pow v (m + n) := by
  have hsi : (∃ k : ℤ, m = k) ∨ I.lt 0 s⁻¹ := hs.imp id (hi s)
  have hv : P.powDefined v m := by
    simpa only [inv_mul_cancel_left₀ hs₀] using S.scale s⁻¹ (s * v) m hsi (inv_ne_zero hs₀) hm
  obtain ⟨hsd, hs_eq⟩ := L.alg.mul_base s v m hs hm hv
  obtain ⟨hv_sum, hv_eq⟩ := L.alg.add v m n hv hn
  exact ⟨hsd, hv_sum, by rw [hs_eq, hv_eq, mul_assoc]⟩

/-- Join two proportional affine powers when the transferred order is integral or the scale is positive. -/
def rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale : CalculusRule := { rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting with
  id := "integration.rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.var "d") (.int 0),
    .or (.int (.var "m")) (.gt (.app2 .mul (.var "b") (.pow (.var "d") (.int (-1)))) (.int 0))] }

theorem rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (S : PositiveScaleLaws I P) (hi : ∀ s, I.lt 0 s → I.lt 0 s⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale.conditions rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale.body rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale.result rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale, rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "v" = v, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨hrel, hd, hs⟩ := hc
  obtain ⟨hm, hn⟩ := hF
  have he : a + b * v = (b * d⁻¹) * (c + d * v) := by
    field_simp
    linear_combination -hrel
  rw [he] at hm ⊢
  have hs₀ := left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)
  obtain ⟨hsd, hsum, hprod⟩ := join_scaled_powers L S hi (hs.imp id And.right) hs₀ hm hn
  refine ⟨hsum, ⟨hd, hsd⟩, ?_⟩
  rw [mul_assoc u, hprod]
  ring

theorem rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale_holds_real : rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale.HoldsForAllExponents .real :=
  rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale_holds_of_laws InterpretationLaws.real PositiveScaleLaws.real inv_pos_real

theorem rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale_holds_off_all_cuts : rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale_holds_of_laws InterpretationLaws.complex PositiveScaleLaws.complex inv_pos_complex

open OSR.Calculus in
/-- `rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScaleWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale.withConstantsOffCut with id := "integration.rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScaleWithConstantsOffCut" }

/-- The heads of `rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScaleWithConstantsOffCut`. -/
noncomputable def rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScaleWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScaleWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScaleWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScaleWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi01_04_01Rule012FunctionTimesTwoPowersOfLinearInFunctionRewritingWithSafeScale_holds_off_all_cuts

/-- Join a power with a power of its scaled base, permitting arbitrary orders for a positive scale. -/
def rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale : CalculusRule := { rubi01_04_01Rule034TwoFunctionPowersRewriting with
  id := "integration.rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale"
  conditions := [.or (.int (.var "m")) (.gt (.var "b") (.int 0))] }

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (S : PositiveScaleLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale.conditions rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale.body
      rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale.result rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale, rubi01_04_01Rule034TwoFunctionPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.and_false,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.cast_one, Int.cast_zero,
    zpow_neg_one, one_mul, ite_false, forall_true_left] at hc hF ⊢
  generalize env "b" = b, env "m" = m, env "n" = n, env "v" = v, env "Fx" = u at *
  obtain ⟨hm, hn⟩ := hF
  have hb : b ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hn)
  have hv : P.powDefined (b * v) m := S.scale b v m hc hb hm
  obtain ⟨hsum, hcomb⟩ := L.alg.add (b * v) m n hv hn
  obtain ⟨hd, hmul⟩ := L.alg.mul_base b v m hc hv hm
  have hd₀ := L.alg.ne_zero _ _ hd
  refine ⟨hsum, ⟨hd, hd₀⟩, ?_⟩
  rw [hcomb, hmul]
  field_simp

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale_holds_real : rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale.HoldsForAllExponents .real :=
  rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale_holds_of_laws InterpretationLaws.real PositiveScaleLaws.real

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale_holds_off_all_cuts : rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale_holds_of_laws InterpretationLaws.complex PositiveScaleLaws.complex

open OSR.Calculus in
/-- `rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScaleWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale.withConstantsOffCut with id := "integration.rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScaleWithConstantsOffCut" }

/-- The heads of `rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScaleWithConstantsOffCut`. -/
noncomputable def rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScaleWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScaleWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScaleWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScaleWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi01_04_01Rule034TwoFunctionPowersRewritingWithSafeScale_holds_off_all_cuts

end OSR.Rubi
