module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! The weighted reduction is also valid on the stationary chart of the affine logarithm.
The moving chart needs a slit-plane value of `c * x ^ n`; this chart complements it
by admitting a defined logarithm on its cut whenever the affine factor is constant. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem affine_log_eq_constant_of_zero {c a b n x : ℂ} (E : HeadInterpretation ℂ)
    (h : b = 0 ∨ n = 0) :
    a + b * Complex.log (c * (PowerExtension.complexWithHeads E).pow x n) = a + b * Complex.log c := by
  rcases h with rfl | rfl
  · simp
  · have h0 := (PowerDerivativeLaws.complexWithHeads E).pow_int x 0
    have h1 : (PowerExtension.complexWithHeads E).pow x 0 = 1 := by simpa using h0
    rw [h1, mul_one]

/-- If `b=0` or `n=0`, the logarithmic factor is constant; the written denominators still matter. -/
def rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAtStationaryLogarithm : CalculusRule :=
  { rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAtStationaryLogarithm"
    legacyId := some "rubi:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p:8"
    conditions :=
      [.ne (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int 0),
       .or (.eq (.var "b") (.int 0)) (.eq (.var "n") (.int 0))] }

def rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAtStationaryLogarithm.heads : List HeadSemantics := []

theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAtStationaryLogarithm_holds_complex :
    rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAtStationaryLogarithm.HoldsForAllExponentsWithHeads
      rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAtStationaryLogarithm.heads .complex :=
  .of_off_all_cuts (by decide) <| by
    refine ⟨by simp [AllHeadsHaveMeaning,
      rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAtStationaryLogarithm.heads],
      fun E _ env hc t hF => ?_⟩
    let P := PowerExtension.complexWithHeads E
    have K := PowerDerivativeLaws.complexWithHeads E
    have hlog : (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log := rfl
    simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAtStationaryLogarithm, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      assignmentWithIntegralValues, K.pow_two, K.pow_neg_one, hlog] at hc hF ⊢
    obtain ⟨hden, hstationary⟩ := hc
    obtain ⟨hq, hn, hL⟩ := hF
    have hShift : ∀ᶠ x in 𝓝 t, P.powDefined (env "d" + env "e" * x ^ 2) (env "q" + -1) :=
      hq.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; rfl)
    have hp := K.hasDerivAt_comp_div (f := fun x : ℂ => env "d" + env "e" * x ^ 2) hq.self_of_nhds
      ((((hasDerivAt_id' t).fun_pow 2).const_mul (env "e")).const_add (env "d"))
    have hstationary' (x : ℂ) := affine_log_eq_constant_of_zero (a := env "a") (c := env "c") (x := x) E hstationary
    have hb0 : env "b" * env "n" = 0 :=
      hstationary.elim (fun h => by rw [h, zero_mul]) (fun h => by rw [h, mul_zero])
    have hq0 := K.ne_zero _ _ hq.self_of_nhds
    refine ⟨⟨hq, ?_⟩, fun Φ h1 h2 => ⟨?_, ?_⟩⟩
    · exact ⟨by simpa using hShift, hn, hL⟩
    · tauto
    have hv := (((hasDerivAt_id' t).fun_mul hp).mul_const (env "a" + env "b" * Complex.log (env "c"))).mul_const
      (2 * env "q" + 1)⁻¹
    have hi := h2.const_mul (2 * env "d" * env "q" * (2 * env "q" + 1)⁻¹)
    refine ((hv.fun_add hi).congr_of_eventuallyEq (.of_forall fun x => ?_)).congr_deriv ?_
    · dsimp only
      rw [hb0, zero_mul, zero_mul, neg_zero, add_zero, hstationary']
    · have hs := K.pow_add_int _ (env "q") (-1) hq0
      simp only [Int.cast_neg, Int.cast_one] at hs
      rw [hstationary', hs]
      simp only [zpow_neg, zpow_one]
      simp only [Nat.reduceSub, pow_one]
      generalize hD : 2 * env "q" + 1 = D at hden ⊢
      field_simp [hden, hq0]
      rw [← hD]
      ring

/-- A nonzero constant on the logarithm cut has a value and a zero derivative in `x`. -/
example :
    let E : HeadInterpretation ℂ := .ofList []
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "n" then 0 else if k = "c" then -1 else 1
    (∀ c ∈ rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAtStationaryLogarithm.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAtStationaryLogarithm.body := by
  dsimp only
  let E : HeadInterpretation ℂ := .ofList []
  have K := PowerDerivativeLaws.complexWithHeads E
  have h0 : (PowerExtension.complexWithHeads E).pow 1 0 = 1 := by
    simpa using K.pow_int 1 0
  have h2 : (2 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  have h1 : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by norm_num)
  norm_num [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionAtStationaryLogarithm, rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_two, h0, E, PowerExtension.complexWithHeads, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, h1, h2]

end OSR.Rubi
