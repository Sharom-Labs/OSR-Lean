module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_12.StatedRules001To010
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.BranchCutDirect
import OSR.Toolkit.SubstitutionRule

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAbsoluteValueForm : CalculusRule := { rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction with
  id := "integration.rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAbsoluteValueForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app1 .ln (.app1 .abs (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1"))) }

def rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = 0`, `b = c = d = e = 1`, and `x = 0`. -/
theorem rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAbsoluteValueForm_holds_real : rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAbsoluteValueForm.HoldsForAllExponentsWithHeads rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAbsoluteValueForm.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAbsoluteValueForm.heads], fun E _ => ?_⟩
  intro env hcs t hF
  have K := PowerDerivativeLaws.realWithHeads E
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAbsoluteValueForm, rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction,
    DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_two, K.pow_neg_one, mul_inv_rev, fc.tan_eq, fc.tan_ne,
    Int.cast_ofNat] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hp : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * t)) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have hu : HasDerivAt (fun v => Real.cos (a + b * v + c * v ^ 2))
      (-Real.sin (a + b * t + c * t ^ 2) * (b + c * (2 * t))) t := (Real.hasDerivAt_cos _).comp t hp
  have h0 : ∀ᶠ v in 𝓝 t, Real.cos (a + b * v + c * v ^ 2) ≠ 0 := hF
  have h1 := h0.self_of_nhds
  have hl := hu.log h1
  have hc : c ≠ 0 := hcs.2.2.2
  refine ⟨hF, fun Φ hΦ => ?_⟩
  refine ⟨⟨⟨.of_forall fun _ => trivial, h0.mono fun v hv => abs_pos.2 hv⟩, .inl hc⟩, ?_⟩
  change HasDerivAt (Φ "I1") (Real.sin (a + b * t + c * t ^ 2) * (Real.cos (a + b * t + c * t ^ 2))⁻¹) t at hΦ

  refine (((hl.const_mul (-(e * (c⁻¹ * 2⁻¹)))).add (hΦ.const_mul ((2 * c * d + -1 * b * e) * (c⁻¹ * 2⁻¹)))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change -(e * Real.log |Real.cos (a + b * v + c * v ^ 2)| * (c⁻¹ * 2⁻¹)) + _ = _
    rw [Real.log_abs]
    simp only [Pi.add_apply]
    ring
  · change _ = (d + e * t) * (Real.sin (a + b * t + c * t ^ 2) * (Real.cos (a + b * t + c * t ^ 2))⁻¹)
    generalize Real.sin (a + b * t + c * t ^ 2) = S at *
    generalize Real.cos (a + b * t + c * t ^ 2) = C at *
    field_simp [hc, h1]
    ring

def rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAwayFromBranchCuts : CalculusRule := { rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction with
  id := "integration.rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAwayFromBranchCuts"
  offCutComplex := [(.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))] }

def rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = 0`, `b = c = d = e = 1`, and `x = 0`. -/
theorem rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAwayFromBranchCuts_holds_complex : rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_recurrence (by decide)
    (by simp [AllHeadsHaveMeaning, rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAwayFromBranchCuts.heads]) ?_ ?_
  · intro E _
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have K := PowerDerivativeLaws.complexWithHeads E
    have hc : env "c" ≠ 0 := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAwayFromBranchCuts, rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction])
    exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
      (hasNonzeroDerivativeNear_sin_quadratic (t := t) (a := env "a" + Real.pi / 2) (b := env "b") hc).congr fun v => by
        rw [show env "a" + Real.pi / 2 + env "b" * v + env "c" * v ^ 2 = env "a" + env "b" * v + env "c" * v ^ 2 + Real.pi / 2 by ring,
          Complex.sin_add_pi_div_two]
        simp [evalWithPowers, K.pow_two]
        rfl⟩
  intro E _ env hcs t hF'
  have hF := hF'.mono fun v h => h.1
  have hC := hF'.mono fun v h => (h.2 (.app1 .cos (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (by simp [rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAwayFromBranchCuts])).2
  have K := PowerDerivativeLaws.complexWithHeads E
  have fc := TrigAndExpLaws.complexWithHeads E
  simp [rubi04_03_12Rule005LinearTimesTanOfQuadraticReductionAwayFromBranchCuts, rubi04_03_12Rule005LinearTimesTanOfQuadraticReduction,
    DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    assignmentWithIntegralValues, ConditionHoldsWithPowers, K.pow_two, K.pow_neg_one, mul_inv_rev, fc.tan_eq, fc.tan_ne,
    Int.cast_ofNat] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hp : HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + c * (2 * t)) t := by
    refine ((((hasDerivAt_id' t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)).congr_deriv ?_
    push_cast
    ring
  have hu : HasDerivAt (fun v => Complex.cos (a + b * v + c * v ^ 2))
      (-Complex.sin (a + b * t + c * t ^ 2) * (b + c * (2 * t))) t := (Complex.hasDerivAt_cos _).comp t hp
  have h0 : ∀ᶠ v in 𝓝 t, Complex.cos (a + b * v + c * v ^ 2) ≠ 0 := hF
  have h1 := h0.self_of_nhds
  have hl := hu.clog hC.self_of_nhds
  have hc : c ≠ 0 := hcs.2.2.2
  refine ⟨hF, fun Φ hΦ => ⟨⟨h0, .inl hc⟩, ?_⟩⟩
  change HasDerivAt (Φ "I1") (Complex.sin (a + b * t + c * t ^ 2) * (Complex.cos (a + b * t + c * t ^ 2))⁻¹) t at hΦ
  refine (((hl.const_mul (-(e * (c⁻¹ * 2⁻¹)))).add (hΦ.const_mul ((2 * c * d + -1 * b * e) * (c⁻¹ * 2⁻¹)))).congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · change -(e * Complex.log (Complex.cos (a + b * v + c * v ^ 2)) * (c⁻¹ * 2⁻¹)) + _ = _
    simp only [Pi.add_apply]
    ring
  · change _ = (d + e * t) * (Complex.sin (a + b * t + c * t ^ 2) * (Complex.cos (a + b * t + c * t ^ 2))⁻¹)
    generalize Complex.sin (a + b * t + c * t ^ 2) = S at *
    generalize Complex.cos (a + b * t + c * t ^ 2) = C at *
    field_simp [hc, h1]
    ring

end OSR.Rubi
