module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_02.StatedRules001To044
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.4.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.5.4.2 #41: pulling the integer power through. -/
theorem rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting.conditions
      rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting.body rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting.result
      rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "String" = String, env "a" = a, env
    "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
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
  have i1 : (↑M0 : 𝕜) + 2 = ((M0 + 2 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h3.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hc, h2, h3] with x c0 h2x h3x
      first
        | (exact K.defined_of_eq_add_int ((-M0) + (-2)) h3x (by push_cast; ring))
        | (rw [e1 x c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t c0]
  rw [K.pow_eq_pow_mul_zpow ((-M0) + (-2)) h3t (show n + (-(↑M0 : 𝕜)) + (-2) = n + (((-M0) + (-2) : ℤ) : 𝕜) by
    push_cast; ring)]
  generalize P.pow (d * I.cos (e + f * t)) n = W at *
  generalize a + b * I.fn .sec (e + f * t) = B1 at *
  clear h
  simp only [fc.sec_eq] at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, zpow_neg, zpow_add₀ c0, zpow_add₀ n_d]
  field_simp
  ring

theorem rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting_holds_real : rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting_holds_complex : rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.5.4.2 #42: pulling the integer power through. -/
theorem rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting.conditions
      rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting.body rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting.result
      rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "String" = String, env "a" = a, env
    "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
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
  have i1 : (↑M0 : 𝕜) + 2 = ((M0 + 2 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h3.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h2, h3] with x s0 h2x h3x
      first
        | (exact K.defined_of_eq_add_int ((-M0) + (-2)) h3x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z2 x s0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [K.pow_eq_pow_mul_zpow ((-M0) + (-2)) h3t (show n + (-(↑M0 : 𝕜)) + (-2) = n + (((-M0) + (-2) : ℤ) : 𝕜) by
    push_cast; ring)]
  generalize P.pow (d * I.sin (e + f * t)) n = W at *
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ n_d]
  field_simp
  ring

theorem rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting_holds_real : rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting_holds_complex : rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.5.4.2 #43: pulling the integer power through. -/
theorem rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting.conditions
      rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting.body rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting.result
      rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "String" = String, env "a" = a, env "b" = b, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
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
  have i1 : (↑M0 : 𝕜) + 2 = ((M0 + 2 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h3.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hc, h2, h3] with x c0 h2x h3x
      first
        | (exact K.defined_of_eq_add_int ((-M0) + (-2)) h3x (by push_cast; ring))
        | (rw [e1 x c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t c0]
  rw [K.pow_eq_pow_mul_zpow ((-M0) + (-2)) h3t (show n + (-(↑M0 : 𝕜)) + (-2) = n + (((-M0) + (-2) : ℤ) : 𝕜) by
    push_cast; ring)]
  generalize P.pow (d * I.cos (e + f * t)) n = W at *
  generalize a + b * I.fn .sec (e + f * t) = B1 at *
  clear h
  simp only [fc.sec_eq] at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, zpow_neg, zpow_add₀ c0, zpow_add₀ n_d]
  field_simp
  ring

theorem rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting_holds_real : rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting_holds_complex : rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.5.4.2 #44: pulling the integer power through. -/
theorem rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting.conditions
      rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting.body rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting.result
      rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "String" = String, env "a" = a, env "b" = b, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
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
  have i1 : (↑M0 : 𝕜) + 2 = ((M0 + 2 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h3.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h2, h3] with x s0 h2x h3x
      first
        | (exact K.defined_of_eq_add_int ((-M0) + (-2)) h3x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z2 x s0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [K.pow_eq_pow_mul_zpow ((-M0) + (-2)) h3t (show n + (-(↑M0 : 𝕜)) + (-2) = n + (((-M0) + (-2) : ℤ) : 𝕜) by
    push_cast; ring)]
  generalize P.pow (d * I.sin (e + f * t)) n = W at *
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ n_d]
  field_simp
  ring

theorem rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting_holds_real : rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting_holds_complex : rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi
