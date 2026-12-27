module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_02.StatedRules009To010
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_01_02.ProofsRules009To010OfXPowerBySubstitution
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionByParts

@[expose] public section
noncomputable section

/-! # Inverse sine and cosine parts with unsplit monomial weights -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem inverse_sine_parts_powers [CharZero 𝕜] (L : InterpretationLaws I P)
    {f : 𝕜 → 𝕜} {u t m n : 𝕜} (hf : ContinuousAt f u) (hft : f u = t)
    (hm : P.powDefined t m) (hn : P.powDefined u n) :
    ∀ᶠ w in 𝓝 u, P.powDefined w (n + 1) ∧ P.powDefined (f w) (m + -1) := by
  have ht : P.powDefined t (m + -1) := L.pow.defined_of_eq_add_int (-1) hm (by push_cast; ring)
  have hu : P.powDefined u (n + 1) := L.pow.defined_of_eq_add_int 1 hn (by push_cast; ring)
  exact (L.pow.defined_nhds _ _ hu).and (hf (hft.symm ▸ L.pow.defined_nhds _ _ ht))

def rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight : CalculusRule := { rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution with
  id := "integration.rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:7"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.pow (.app2 .mul (.app1 .sin (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.pow (.var "c") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .sin (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.int 2)))))))]
  conditions := [.ne (.var "n") (.int (-1)), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

noncomputable def rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight.heads : List HeadSemantics := []

theorem rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight.conditions rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight.body rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight.result rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight.integrals rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight.substs := by
  refine L.substitution_holds_near_point_with_boundary_term fun env hc t hF => ?_
  simp only [rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight, rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨n1, b0, c0⟩ := hc
  have n1' : env "n" + 1 ≠ 0 := fun h => n1 (by linear_combination h)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have z0 := ic.arcsin_ne _ _ t (hF.mono fun v hv => hv.2.1) hu c0
  have hF0 := hF.self_of_nhds
  obtain ⟨hm, hA, hn⟩ := hF0
  have hr := ic.arcsin_root _ hA
  have r0 := ic.root_ne_zero hr z0
  have hW : HasDerivAt (fun v => I.fn .arcsin (env "c" * v))
      (1 * env "c" * (I.root (1 - (env "c" * t) ^ 2) 2)⁻¹) t :=
    ((ic.arcsin _ hA z0).comp t hu).congr_deriv (by ring)
  have eS : I.sin (-1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arcsin (env "c" * t)) * (env "b")⁻¹) =
      env "c" * t := by
    rw [show -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arcsin (env "c" * t)) * (env "b")⁻¹ =
      I.fn .arcsin (env "c" * t) by field_simp; ring]
    exact V.sin_arcsin _ hA
  have n2 : ∀ v, P.powDefined v (env "n") → P.powDefined v (env "n" + 1) := fun v h =>
    L.pow.defined_of_eq_add_int 1 h (by push_cast; ring)
  refine ⟨_, _, _, _, -1 * 1 * (env "b" ^ 2 * env "c" ^ 2 * (env "n" + 1))⁻¹,
    (hW.const_mul (env "b")).const_add (env "a"), Section05_01_02.hasDerivAt_inverse_sine_parts_boundary_term L ic b0 c0 n1' (by ring) hW z0 hr hm hn,
    hF.mono fun v hv => hv.2.1, fun v => rfl, ?_, ?_, hF.mono fun v hv Φ => ⟨?_, by ring⟩⟩
  · have hS : HasDerivAt (fun w => I.sin (-1 * env "a" * (env "b")⁻¹ + w * (env "b")⁻¹)) _
        (env "a" + env "b" * I.fn .arcsin (env "c" * t)) :=
      (L.fn.sin _).comp _ (((hasDerivAt_id' _).mul_const (env "b")⁻¹).const_add _)
    have back := (congrArg (· * (env "c")⁻¹) eS).trans (show _ = t by field_simp)
    have h := inverse_sine_parts_powers L (hS.continuousAt.mul continuousAt_const) back hm hn
    filter_upwards [h] with w hw
    exact ⟨hw.1, ⟨⟨⟨b0, b0⟩, c0⟩, by simpa only [mul_one, Pi.mul_apply] using hw.2⟩, b0, b0⟩
  · rw [eS, show env "c" * t * (env "c")⁻¹ = t by field_simp]
    clear hW
    generalize I.root (1 - (env "c" * t) ^ 2) 2 = r at *
    field_simp
    ring
  · obtain ⟨h1, h2, h3⟩ := hv
    have h4 := ic.arcsin_root _ h2
    rw [show 1 - (env "c" * v) ^ 2 = 1 + -1 * env "c" ^ 2 * v ^ 2 by ring] at h4
    exact ⟨⟨⟨⟨h1, h4⟩, h2, n2 _ h3⟩, mul_ne_zero (mul_ne_zero b0 c0) n1'⟩, mul_ne_zero (mul_ne_zero (pow_ne_zero 2 b0) (pow_ne_zero 2 c0)) n1'⟩

theorem rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight.heads rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight.heads], fun E _ => rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight.heads rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight.heads], fun E _ =>
    rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

def rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight : CalculusRule := { rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution with
  id := "integration.rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.2 (d x)^m (a+b arcsin(c x))^n:8"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "m"))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.pow (.app2 .mul (.app1 .cos (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.pow (.var "c") (.int (-1)))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app1 .cos (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.int 2)))))))]
  conditions := [.ne (.var "n") (.int (-1)), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

noncomputable def rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight.heads : List HeadSemantics := []

theorem rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (V : InverseFunctionValueLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight.conditions rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight.body rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight.result rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight.integrals rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight.substs := by
  refine L.substitution_holds_near_point_with_boundary_term fun env hc t hF => ?_
  simp only [rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight, rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨n1, b0, c0⟩ := hc
  have n1' : env "n" + 1 ≠ 0 := fun h => n1 (by linear_combination h)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have z0 := ic.arcsin_ne _ _ t (hF.mono fun v hv => ((ic.arccos_iff _).1 hv.2.1)) hu c0
  have hF0 := hF.self_of_nhds
  obtain ⟨hm, hA, hn⟩ := hF0
  have hr := ic.arcsin_root _ ((ic.arccos_iff _).1 hA)
  have r0 := ic.root_ne_zero hr z0
  have hW : HasDerivAt (fun v => I.fn .arccos (env "c" * v))
      ((-1) * env "c" * (I.root (1 - (env "c" * t) ^ 2) 2)⁻¹) t :=
    ((ic.arccos _ ((ic.arccos_iff _).1 hA) z0).comp t hu).congr_deriv (by ring)
  have eS : I.cos (-1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccos (env "c" * t)) * (env "b")⁻¹) =
      env "c" * t := by
    rw [show -1 * env "a" * (env "b")⁻¹ + (env "a" + env "b" * I.fn .arccos (env "c" * t)) * (env "b")⁻¹ =
      I.fn .arccos (env "c" * t) by field_simp; ring]
    exact V.cos_arccos _ hA
  have n2 : ∀ v, P.powDefined v (env "n") → P.powDefined v (env "n" + 1) := fun v h =>
    L.pow.defined_of_eq_add_int 1 h (by push_cast; ring)
  refine ⟨_, _, _, _, -1 * 1 * (env "b" ^ 2 * env "c" ^ 2 * (env "n" + 1))⁻¹,
    (hW.const_mul (env "b")).const_add (env "a"), Section05_01_02.hasDerivAt_inverse_sine_parts_boundary_term L ic b0 c0 n1' (by ring) hW z0 hr hm hn,
    hF.mono fun v hv => hv.2.1, fun v => rfl, ?_, ?_, hF.mono fun v hv Φ => ⟨?_, by ring⟩⟩
  · have hS : HasDerivAt (fun w => I.cos (-1 * env "a" * (env "b")⁻¹ + w * (env "b")⁻¹)) _
        (env "a" + env "b" * I.fn .arccos (env "c" * t)) :=
      (L.fn.cos _).comp _ (((hasDerivAt_id' _).mul_const (env "b")⁻¹).const_add _)
    have back := (congrArg (· * (env "c")⁻¹) eS).trans (show _ = t by field_simp)
    have h := inverse_sine_parts_powers L (hS.continuousAt.mul continuousAt_const) back hm hn
    filter_upwards [h] with w hw
    exact ⟨hw.1, ⟨⟨⟨b0, b0⟩, c0⟩, by simpa only [mul_one, Pi.mul_apply] using hw.2⟩, b0, b0⟩
  · rw [eS, show env "c" * t * (env "c")⁻¹ = t by field_simp]
    clear hW
    generalize I.root (1 - (env "c" * t) ^ 2) 2 = r at *
    field_simp
    ring
  · obtain ⟨h1, h2, h3⟩ := hv
    have h4 := ic.arcsin_root _ ((ic.arccos_iff _).1 h2)
    rw [show 1 - (env "c" * v) ^ 2 = 1 + -1 * env "c" ^ 2 * v ^ 2 by ring] at h4
    exact ⟨⟨⟨⟨h1, h4⟩, h2, n2 _ h3⟩, mul_ne_zero (mul_ne_zero b0 c0) n1'⟩, mul_ne_zero (mul_ne_zero (pow_ne_zero 2 b0) (pow_ne_zero 2 c0)) n1'⟩

theorem rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight.heads rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight.heads], fun E _ => rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (InverseFunctionValueLaws.real_with_heads E)⟩

theorem rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight.heads rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight.heads], fun E _ =>
    rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (InverseFunctionValueLaws.complexWithHeads E)⟩

example :
    let env : String → ℝ := fun k => if k = "a" then 1 else
      if k = "m" ∨ k = "x" then 1 / 2 else 1
    AllConditionsHold .real .real env rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight.conditions ∧
      TermIsDefined .real .real env rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight.body := by
  norm_num [rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitutionWithUnsplitWeight, rubi05_01_02Rule009XPowerTimesPowerOfLinearInArcsinSubstitution, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  have h := Real.arcsin_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)
  left
  linarith

example :
    let env : String → ℝ := fun k => if k = "a" then 5 else if k = "c" then -1 else
      if k = "m" ∨ k = "x" then 1 / 2 else 1
    AllConditionsHold .real .real env rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight.conditions ∧
      TermIsDefined .real .real env rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight.body := by
  norm_num [rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitutionWithUnsplitWeight, rubi05_01_02Rule010XPowerTimesPowerOfLinearInArccosSubstitution, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, Expr.closed, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  have h := Real.arccos_nonneg (-(1 / 2))
  left
  linarith

end OSR.Rubi
