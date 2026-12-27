module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules034To053OfThreePowersOfSinOrCos
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Match the frequencies up to sign, without using complex absolute value. -/
def rubi04_07_04Rule053CosPowerTimesSinClosedFormMatchedFrequency : CalculusRule :=
  { rubi04_07_04Rule053CosPowerTimesSinClosedForm with
    id := "integration.rubi04_07_04Rule053CosPowerTimesSinClosedFormMatchedFrequency"
    conditions := [(.eq (.pow (.var "d") (.int 2))
      (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 2))) (.int 2))),
      (.ne (.var "m") (.int (-1))),
      (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)),
      (.ne (.var "e") (.int 0)), (.ne (.var "b") (.int 0)),
      (.ne (.var "m") (.int 0)), (.ne (.var "d") (.int 0))]
    description := "Cosine-power closed form with matched frequencies and nonzero denominator" }

private theorem matched_frequency_derivative {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hodd : ∀ x : K, I.sin (-x) = -I.sin x) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_04Rule053CosPowerTimesSinClosedFormMatchedFrequency.conditions
      rubi04_07_04Rule053CosPowerTimesSinClosedFormMatchedFrequency.body
      rubi04_07_04Rule053CosPowerTimesSinClosedFormMatchedFrequency.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi04_07_04Rule053CosPowerTimesSinClosedFormMatchedFrequency] at hc hF ⊢
  have h := hF.self_of_nhds
  slope_values [rubi04_07_04Rule053CosPowerTimesSinClosedForm] at hc h hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  obtain ⟨hfreq, hm, hphase, he, hb, _, hd⟩ := hc
  have hm1 : m + 1 ≠ 0 := fun hz => hm (by linear_combination hz)
  have hden : d * e * (m + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hd he) hm1
  let u := fun x : K => a + b * x
  let Z := fun x : K => e * I.cos (u x)
  have hangle : I.sin (c + d * t) = ((m + 2) * b) * d⁻¹ * I.sin ((m + 2) * u t) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hfreq with hh | hh
    · have hline : c + d * t = (m + 2) * u t := by
        dsimp [u]
        apply (mul_left_cancel₀ hb)
        rw [hh] at hphase ⊢
        linear_combination hphase
      have hbd : (m + 2) * b = d := by rw [hh]; ring
      rw [hline, hbd, mul_inv_cancel₀ hd, one_mul]
    · have hline : c + d * t = -((m + 2) * u t) := by
        dsimp [u]
        apply (mul_left_cancel₀ hb)
        rw [hh] at hphase ⊢
        linear_combination hphase
      have hbd : (m + 2) * b = -d := by rw [hh]; ring
      rw [hline, hodd, hbd, neg_mul, mul_inv_cancel₀ hd, neg_one_mul]
  have hu : HasDerivAt u b t := by
    simpa only [u, id_eq, mul_one] using ((hasDerivAt_id t).const_mul b).const_add a
  have hZ : HasDerivAt Z (e * (-I.sin (u t) * b)) t := ((L.fn.cos (u t)).comp t hu).const_mul e
  have hp := hasDerivAt_pow_add_one L.pow (f := Z) (t := t) h hZ
  have hcos := (L.fn.cos ((m + 1) * u t)).comp t (hu.const_mul (m + 1))
  refine ⟨fun v => (-1 * (m + 2) * P.pow (Z v) (m + 1) * I.cos ((m + 1) * u v)) * (d * e * (m + 1))⁻¹,
    P.pow (Z t) m * I.sin (c + d * t), ?_, ?_, ?_⟩
  · refine ((((hp.const_mul (-1 * (m + 2))).mul hcos)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def]
    rw [L.pow.pow_add_one _ (L.pow.ne_zero _ _ h), hangle,
      show (m + 2) * u t = (m + 1) * u t + u t by ring, L.fn.sin_add ((m + 1) * u t) (u t)]
    dsimp [Z]
    field_simp
    ring
  · rfl
  · filter_upwards [hF] with v hv
    exact ⟨⟨L.pow.defined_add_one hv, hden⟩, rfl⟩

/-- Instance: `a = c = 0`, `b = e = m = 1`, `d = 3`, and `x = π/6`.
The cosine base is positive and the two frequencies match. -/
theorem rubi04_07_04Rule053CosPowerTimesSinClosedFormMatchedFrequency_holds_real : rubi04_07_04Rule053CosPowerTimesSinClosedFormMatchedFrequency.HoldsForAllExponents .real :=
  matched_frequency_derivative InterpretationLaws.real Real.sin_neg

/-- Instance: `a = c = 0`, `b = e = m = 1`, `d = 3`, and `x = π/6`.
The cosine base is positive and the two frequencies match. -/
theorem rubi04_07_04Rule053CosPowerTimesSinClosedFormMatchedFrequency_holds_complex : rubi04_07_04Rule053CosPowerTimesSinClosedFormMatchedFrequency.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  matched_frequency_derivative InterpretationLaws.complex Complex.sin_neg

end OSR.Rubi
