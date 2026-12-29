module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules002To046
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Toolkit

@[expose] public section
noncomputable section

/-! # Reciprocal secant and cosecant shifts at any unchanged order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Only the order carried across the reciprocal needs to be integral. -/
def rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder : CalculusRule := { rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting with
  id := "integration.rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:44"
  conditions := [.int (.var "m")] }

private theorem rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder.conditions
      rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder.body rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder.result
      rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder, rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨M0, hi_m⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.sec_ne _ h
  have z1 : ∀ x, I.cos (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 := by
    intro x c0
    exact c0
  have e1 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      b + a * I.cos (e + f * x) = (a + b * I.fn .sec (e + f * x)) * I.cos (e + f * x) := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
    ring
  have e2 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      d * I.cos (e + f * x) = d * (I.fn .sec (e + f * x))⁻¹ := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hc, h2, h5] with x c0 h2x h5x
      first
        | (rw [e2 x c0]; exact K.defined_of_eq_add_int ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t c0]
  rw [e2 t c0]
  rw [K.pow_eq_pow_mul_zpow ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.fn .sec (e + f * t))⁻¹) n = W at *
  generalize a + b * I.fn .sec (e + f * t) = B1 at *
  clear h
  simp only [fc.sec_eq] at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp

theorem rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder_holds_real : rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder_holds_complex : rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule045PowerOfLinearInSecTimesPowerOfOneOverSecRewritingAtAnyReciprocalOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- Only the order carried across the reciprocal needs to be integral. -/
def rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder : CalculusRule := { rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting with
  id := "integration.rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.2.1 (a+b sec)^m (c+d sec)^n:45"
  conditions := [.int (.var "m")] }

private theorem rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder.conditions
      rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder.body rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder.result
      rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder, rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨M0, hi_m⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.sin (e + f * x) = (a + b * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      d * I.sin (e + f * x) = d * (I.fn .csc (e + f * x))⁻¹ := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h2, h5] with x s0 h2x h5x
      first
        | (rw [e2 x s0]; exact K.defined_of_eq_add_int ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z2 x s0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [e2 t s0]
  rw [K.pow_eq_pow_mul_zpow ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.fn .csc (e + f * t))⁻¹) n = W at *
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp

theorem rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder_holds_real : rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder.HoldsForAllExponents .real :=
  rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder_holds_complex : rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_01Rule046PowerOfLinearInCscTimesPowerOfOneOverCscRewritingAtAnyReciprocalOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
