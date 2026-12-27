module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_01.StatedRules002To015
public import OSR.Toolkit.ExponentialBase
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Integration by parts for affine powers beside powers of an exponential -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem hasDerivAt_nested_exp_power (K : PowerDerivativeLaws I P)
    (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) {b F g e f n t : 𝕜}
    (hE : ∀ᶠ v in 𝓝 t, P.powDefined F (g * (e + f * v)))
    (hN : P.powDefined (b * P.pow F (g * (e + f * t))) n) :
    HasDerivAt (fun v => P.pow (b * P.pow F (g * (e + f * v))) n)
      (f * g * n * I.ln F * P.pow (b * P.pow F (g * (e + f * t))) n) t := by
  have hx := K.ne_zero _ _ hN
  have hG := B.hasDerivAt_pow_comp C ((hasDerivAt_const_add_const_mul_id e f t).const_mul g) hE
  refine (K.hasDerivAt_comp_div (f := fun v => b * P.pow F (g * (e + f * v))) hN (hG.const_mul b)).congr_deriv ?_
  generalize P.pow F (g * (e + f * t)) = u at hx ⊢
  have hb := left_ne_zero_of_mul hx
  have hu := right_ne_zero_of_mul hx
  field_simp

/-- Integrate by parts with the denominators and defined logarithm of the printed formula. -/
def rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions : CalculusRule := { rubi02_01Rule002LinearPowerTimesExpPowerReduction with
  id := "integration.rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions"
  conditions := [.ne (.var "f") (.int 0), .ne (.var "g") (.int 0), .ne (.var "n") (.int 0),
    .ne (.app1 .ln (.var "F")) (.int 0)] }

def rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P)
    (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions.conditions rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions.body
      rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions.result rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions, rubi02_01Rule002LinearPowerTimesExpPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, -mul_inv_rev] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "F" = F, env "g" = g,
    env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨hX, hE, hN⟩ := hF
  have hG := hasDerivAt_nested_exp_power K B C hE hN.self_of_nhds
  obtain ⟨hf, hg, hn, hlog, hl⟩ := hcs
  have hden := mul_ne_zero (mul_ne_zero (mul_ne_zero hf hg) hn) hl
  have hX' := hX.mono fun _ h => K.defined_add_neg_one h
  have ht := K.ne_zero _ _ hX.self_of_nhds
  refine ⟨by tauto, fun Φ H => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_affine_pow_div hX.self_of_nhds).fun_mul hG).mul_const
    (f * g * n * I.ln F)⁻¹).fun_add
    ((H.const_mul (d * m * (f * g * n * I.ln F)⁻¹)).fun_neg)).congr_deriv ?_
  rw [K.pow_add_neg_one m ht]
  field_simp
  ring

theorem rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions.heads rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions.heads rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["g"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_01Rule002LinearPowerTimesExpPowerReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (ExponentialBaseLaws.complex E) (TrigAndExpLaws.complexWithHeads E)⟩

/-- Integrate by parts with the denominators and defined logarithm of the printed formula. -/
def rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions : CalculusRule := { rubi02_01Rule003LinearPowerTimesExpPowerReduction with
  id := "integration.rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions"
  conditions := [.ne (.var "d") (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .defined (.app1 .ln (.var "F"))] }

def rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions_holds_of_laws (K : PowerDerivativeLaws I P)
    (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions.conditions rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions.body
      rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions.result rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions, rubi02_01Rule003LinearPowerTimesExpPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_neg_one, -mul_inv_rev] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "F" = F, env "g" = g,
    env "e" = e, env "f" = f, env "n" = n at *
  obtain ⟨hX, hE, hN⟩ := hF
  have hG := hasDerivAt_nested_exp_power K B C hE hN.self_of_nhds
  obtain ⟨hd, hm, hl⟩ := hcs
  have hden := mul_ne_zero hd hm
  have hX' := hX.mono fun _ h => K.defined_add_one h
  obtain ⟨hx, hp⟩ := linear_pow_succ_eq_and_hasDerivAt K hX.self_of_nhds
  refine ⟨by tauto, fun Φ H => ⟨by tauto, ?_⟩⟩
  refine (((hp.fun_mul hG).mul_const (d * (m + 1))⁻¹).fun_add
    ((H.const_mul (f * g * n * I.ln F * (d * (m + 1))⁻¹)).fun_neg)).congr_deriv ?_
  rw [hx]
  field_simp
  ring

theorem rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions.heads rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
      (ExponentialBaseLaws.real E) (TrigAndExpLaws.realWithHeads E)⟩

theorem rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions.heads rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["g"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions.heads], fun E _ =>
    rubi02_01Rule003LinearPowerTimesExpPowerReductionWithDenominatorConditions_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
      (ExponentialBaseLaws.complex E) (TrigAndExpLaws.complexWithHeads E)⟩

end OSR.Rubi
