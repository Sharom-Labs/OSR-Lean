module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules027To050OfXPowerTimesSinOrCosOfBinomial
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Written integration by parts for balanced binomial phases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the printed divisor and require balance only when the trigonometric factor varies. -/
def rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor : CalculusRule := { rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction with
  id := "integration.rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.eq (.app2 .add (.var "m") (.var "n")) (.int 0))
      (.eq (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))] }

theorem rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (T : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor.conditions
      rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor.body rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor.result rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor, rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hd, ha⟩ := hcs
  obtain ⟨hm, hn, hp⟩ := hF
  have hm1 := hm.mono fun _ h => K.defined_add_one h
  have hp1 := hp.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ H => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hm.self_of_nhds
  have hu := ((K.hasDerivAt_pow_div hn.self_of_nhds).const_mul b).const_add a
  have hg := (T.sin _).comp t hu
  have hP := K.hasDerivAt_comp_div (f := fun x => I.sin (a + b * P.pow x n)) hp.self_of_nhds hg
  have D := ((K.hasDerivAt_pow_div hm1.self_of_nhds).fun_mul hP).mul_const (m + 1)⁻¹
  refine (D.fun_add ((H.const_mul (b * n * p * (m + 1)⁻¹)).fun_neg)).congr_deriv ?_
  simp only [Function.comp, K.pow_add_one _ ht, K.pow_add_neg_one _ (K.ne_zero _ _ hp.self_of_nhds)]
  have hV : b * n * p * (P.pow t m * P.pow t n) = b * n * p := by
    rcases ha with h | h
    · rw [← (A.add _ _ _ hm.self_of_nhds hn.self_of_nhds).2, h]
      simp [show P.pow t 0 = 1 from by simpa using K.pow_int t 0]
    · rcases h with (h | h) | h <;> simp [h]
  have hs := K.ne_zero _ _ hp.self_of_nhds
  generalize P.pow t m = M at *
  generalize P.pow t n = N at *
  generalize P.pow (I.sin (a + b * N)) p = Q at *
  generalize I.sin (a + b * N) = S at *
  generalize I.cos (a + b * N) = C at *
  field_simp
  linear_combination Q * C * hV

theorem rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor_holds_real : rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor.HoldsForAllExponents .real :=
  rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real TrigAndExpLaws.real

theorem rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor_holds_complex : rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReductionWithBalanceOrConstantFactor_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex TrigAndExpLaws.complex

/-- Keep the printed divisor and require balance only when the trigonometric factor varies. -/
def rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor : CalculusRule := { rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction with
  id := "integration.rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.eq (.app2 .add (.var "m") (.var "n")) (.int 0))
      (.eq (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))] }

theorem rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (T : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor.conditions
      rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor.body rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor.result rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor, rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨hd, ha⟩ := hcs
  obtain ⟨hm, hn, hp⟩ := hF
  have hm1 := hm.mono fun _ h => K.defined_add_one h
  have hp1 := hp.mono fun _ h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ H => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hm.self_of_nhds
  have hu := ((K.hasDerivAt_pow_div hn.self_of_nhds).const_mul b).const_add a
  have hg := (T.cos _).comp t hu
  have hP := K.hasDerivAt_comp_div (f := fun x => I.cos (a + b * P.pow x n)) hp.self_of_nhds hg
  have D := ((K.hasDerivAt_pow_div hm1.self_of_nhds).fun_mul hP).mul_const (m + 1)⁻¹
  refine (D.fun_add (H.const_mul (b * n * p * (m + 1)⁻¹))).congr_deriv ?_
  simp only [Function.comp, K.pow_add_one _ ht, K.pow_add_neg_one _ (K.ne_zero _ _ hp.self_of_nhds)]
  have hV : b * n * p * (P.pow t m * P.pow t n) = b * n * p := by
    rcases ha with h | h
    · rw [← (A.add _ _ _ hm.self_of_nhds hn.self_of_nhds).2, h]
      simp [show P.pow t 0 = 1 from by simpa using K.pow_int t 0]
    · rcases h with (h | h) | h <;> simp [h]
  have hs := K.ne_zero _ _ hp.self_of_nhds
  generalize P.pow t m = M at *
  generalize P.pow t n = N at *
  generalize P.pow (I.cos (a + b * N)) p = Q at *
  generalize I.cos (a + b * N) = S at *
  generalize I.sin (a + b * N) = C at *
  field_simp
  linear_combination -Q * C * hV

theorem rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor_holds_real : rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor.HoldsForAllExponents .real :=
  rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real TrigAndExpLaws.real

theorem rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor_holds_complex : rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReductionWithBalanceOrConstantFactor_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
