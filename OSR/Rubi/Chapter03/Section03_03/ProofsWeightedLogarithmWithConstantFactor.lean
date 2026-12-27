module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.NestedMonomialPrimitive

@[expose] public noncomputable section

/-! # Integrate a power times a monomial logarithm with a constant log factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def weightedLogMonomialArgument : Expr := .app2 .mul (.var "f") (.pow (.var "x") (.var "m"))

def weightedLogAffineArgument : Expr :=
  .app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))

def weightedLogAffineConstant : Condition :=
  .eq (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.int 0)

def weightedLogConstantFactorRule (src : CalculusRule) (name : String) (moving : Bool) : CalculusRule :=
  let Q := Expr.app2 .add (.int 1) (.var "q")
  let invQ := Expr.pow Q (.int (-1))
  let V := Expr.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "g") (.var "x")) (.var "q"))) invQ
  let L := Expr.app2 .sub (.app1 .ln weightedLogMonomialArgument) (.app2 .mul (.var "m") invQ)
  let C := Expr.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln weightedLogAffineArgument))
  { src with
    id := name
    shape := .antideriv
    conditions := [.ne Q (.int 0), weightedLogAffineConstant,
      if moving then .ne (.var "m") (.int 0) else .eq (.var "m") (.int 0)]
    result := .app2 .mul (.app2 .mul V L) C
    integrals := []
    offCutComplex := if moving then [weightedLogMonomialArgument] else []
    description := "Integrate the monomial logarithm with a constant affine-log factor" }

private theorem weighted_log_affine_constant (a b c d e n : ℂ) (h : (b = 0 ∨ e = 0) ∨ n = 0) (v t : ℂ) :
    a + b * Complex.log (c * (d + e * v) ^ n) = a + b * Complex.log (c * (d + e * t) ^ n) := by
  rcases h with (rfl | rfl) | rfl <;> simp

private theorem weighted_monomial_log_derivative (E : HeadInterpretation ℂ) (a b c d e g m n q t : ℂ)
    (L : ℂ → ℂ) (hC : (b = 0 ∨ e = 0) ∨ n = 0) (hq : 1 + q ≠ 0)
    (hW : (PowerExtension.complexWithHeads E).powDefined (g * t) q) (hL : HasDerivAt L (m / t) t) :
    let W := fun v : ℂ => (PowerExtension.complexWithHeads E).pow (g * v) q
    let C := fun v : ℂ => a + b * Complex.log (c * (d + e * v) ^ n)
    HasDerivAt (fun v => v * W v * (1 + q)⁻¹ * (L v - m * (1 + q)⁻¹) * C v) (W t * L t * C t) t := by
  dsimp only
  let K := PowerDerivativeLaws.complexWithHeads E
  have hgt := K.ne_zero _ _ hW
  have hD := K.hasDerivAt_comp_div (f := fun v => g * v) hW ((hasDerivAt_id' t).const_mul g)
  have hD' := hD.congr_deriv (show _ = q * (PowerExtension.complexWithHeads E).pow (g * t) q / t by
    field_simp [left_ne_zero_of_mul hgt])
  have hV := hasDerivAt_monomial_primitive (right_ne_zero_of_mul hgt) hq hD'
  refine hasDerivAt_congr_of_forall_eq ((hV.fun_mul (hL.sub_const (m * (1 + q)⁻¹))).mul_const (a + b * Complex.log (c * (d + e * t) ^ n))) (fun v => ?_) ?_
  · rw [weighted_log_affine_constant a b c d e n hC v t]
  · field_simp [right_ne_zero_of_mul hgt, hq]
    ring

def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog : CalculusRule :=
  weightedLogConstantFactorRule rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReduction
    "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog" true

def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog.heads : List HeadSemantics := []

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog_holds_off_all_cuts :
    rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog.HoldsOffAllCutsWithHeads
      rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env cs t hF arg ha => ?_
    obtain rfl := List.mem_singleton.1 ha
    have hm : env "m" ≠ 0 := ne_zero_of_conditionHoldsWithPowers cs "m" (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hf : env "f" ≠ 0 := left_ne_zero_of_mul hF.self_of_nhds.1.2.2
    have hPow : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "m") :=
      hF.mono fun _ h => h.1.2.1.2.2.2.resolve_left (by simp [Expr.closed])
    exact ⟨hF.mono fun _ h => h.1.2.1,
      (((HasNonzeroDerivativeNear.var t).pow hm hPow).const_mul hf).congr fun v => by
        simp [weightedLogMonomialArgument, evalWithPowers, PowerExtension.complexWithHeads]⟩
  · change AntiderivativeHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x"
      rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog.conditions
      (undefinedOnBranchCutsOf rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReduction.body [weightedLogMonomialArgument])
      rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog.result
    intro env hc t hF
    simp only [evalWithPowers_undefinedOnBranchCutsOf]
    have hF' := hF.mono fun _ hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ [weightedLogMonomialArgument]).1 hv
    have hS := (hF'.self_of_nhds.2 _ List.mem_cons_self).2
    have hB := hF'.mono fun _ hv => hv.1
    have K := PowerDerivativeLaws.complexWithHeads E
    simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog,
      rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReduction, weightedLogConstantFactorRule,
      weightedLogAffineConstant, weightedLogAffineArgument, weightedLogMonomialArgument, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, K.pow_neg_one, -eventually_and] at hc hB hS ⊢
    obtain ⟨hq, hC, _⟩ := hc
    have ht := hB.self_of_nhds
    have hL := (Complex.hasDerivAt_log hS).comp t ((K.hasDerivAt_pow_div ht.1.2.1).const_mul (env "f"))
    have hn := Complex.slitPlane_ne_zero hS
    have hL' : HasDerivAt (fun v => Complex.log (env "f" * v ^ env "m")) (env "m" / t) t := by
      refine hL.congr_deriv ?_
      field_simp [left_ne_zero_of_mul hn, right_ne_zero_of_mul hn, K.ne_zero _ _ ht.1.2.1]
    refine ⟨?_, weighted_monomial_log_derivative E _ _ _ _ _ _ _ _ _ _ _ hC hq ht.1.1 hL'⟩
    exact hB.mono fun _ h => by tauto

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog_holds_complex :
    rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog.HoldsForAllExponentsWithHeads
      rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog.heads .complex := .of_off_all_cuts (by decide) rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog_holds_off_all_cuts

def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantBothLogs : CalculusRule :=
  weightedLogConstantFactorRule rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReduction "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantBothLogs" false

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantBothLogs_holds_off_all_cuts : rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantBothLogs.HoldsOffAllCuts .complex := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  have K := PowerDerivativeLaws.complex
  simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantBothLogs, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReduction, weightedLogConstantFactorRule, weightedLogAffineConstant, weightedLogAffineArgument,
    weightedLogMonomialArgument, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
    -eventually_and] at hc hF ⊢
  obtain ⟨hq, hC, hm⟩ := hc
  have ht := hF.self_of_nhds
  have hL : HasDerivAt (fun v => Complex.log (env "f" * v ^ env "m")) (env "m" / t) t := by
    simpa [hm, Complex.cpow_zero] using (hasDerivAt_const t (Complex.log (env "f")))
  exact ⟨hF.mono (fun _ h => by tauto), weighted_monomial_log_derivative FieldInterpretation.complex.ext
    _ _ _ _ _ _ _ _ _ _ _ hC hq ht.1.1 hL⟩

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantBothLogs_holds_complex : rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantBothLogs.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantBothLogs_holds_off_all_cuts

def weightedAffineLogCutSample (moving : Bool) (k : String) : ℂ :=
  if k = "e" then 0 else if k = "c" then -1 else if !moving ∧ k = "m" then 0
  else if !moving ∧ k = "f" then -1 else 1

def WeightedAffineLogCutInstance (r : CalculusRule) (moving : Bool) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex (weightedAffineLogCutSample moving) c) ∧
  DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (weightedAffineLogCutSample moving)
    (undefinedOnBranchCutsOf r.body r.offCutComplex)

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog_instance : WeightedAffineLogCutInstance rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog true := by
  norm_num [WeightedAffineLogCutInstance, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReduction, weightedAffineLogCutSample, weightedLogConstantFactorRule,
    weightedLogAffineConstant, weightedLogMonomialArgument, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, undefinedOnBranchCutsOf, Expr.closed, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff]

def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantAffineLog : CalculusRule :=
  weightedLogConstantFactorRule rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantAffineLog" true

def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantAffineLog.heads : List HeadSemantics := []

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantAffineLog_holds_complex : rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantAffineLog.HoldsForAllExponentsWithHeads rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantAffineLog.heads .complex := .of_off_all_cuts (by decide) <|
  rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog_holds_off_all_cuts

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantAffineLog_instance : WeightedAffineLogCutInstance rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantAffineLog true := rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantAffineLog_instance

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantBothLogs_instance : WeightedAffineLogCutInstance rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantBothLogs false := by
  norm_num [WeightedAffineLogCutInstance, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantBothLogs, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReduction, weightedAffineLogCutSample, weightedLogConstantFactorRule,
    weightedLogAffineConstant, weightedLogMonomialArgument, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, undefinedOnBranchCutsOf, Expr.closed, FieldInterpretation.complex, PowerExtension.complex,
    Complex.mem_slitPlane_iff]

def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantBothLogs : CalculusRule :=
  weightedLogConstantFactorRule rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantBothLogs" false

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantBothLogs_holds_complex : rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantBothLogs.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantBothLogs_holds_off_all_cuts

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantBothLogs_instance : WeightedAffineLogCutInstance rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyConstantBothLogs false := rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionConstantBothLogs_instance

end OSR.Rubi
