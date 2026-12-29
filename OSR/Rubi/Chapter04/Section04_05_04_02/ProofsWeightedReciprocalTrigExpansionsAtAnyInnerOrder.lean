module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_02.StatedRules001To044
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Weighted reciprocal-trig expansions at arbitrary inner orders -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

def rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder : CalculusRule := { rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting with
  id := "integration.rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):41"
  conditions := [.int (.var "m")] }

theorem rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder.conditions
      rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder.body rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder.result
      rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder, rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "String" = String, env "a" = a, env
    "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨M0, hi_m⟩ := hcs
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

theorem rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder_holds_real : rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder_instance_real :
    let r := rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder
    let env : String → ℝ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" ∨ s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder, rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder_holds_complex : rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder_instance_complex :
    let r := rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder
    let env : String → ℂ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" ∨ s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewritingAtAnyInnerOrder, rubi04_05_04_02Rule041PowerOfLinearInSecTimesCosPowerTimesQuadraticInSecRewriting, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_cos]
  simp [Complex.mem_slitPlane_iff, Real.cos_pi_div_four]

def rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder : CalculusRule := { rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting with
  id := "integration.rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):42"
  conditions := [.int (.var "m")] }

theorem rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder.conditions
      rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder.body rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder.result
      rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder, rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "String" = String, env "a" = a, env
    "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨M0, hi_m⟩ := hcs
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

theorem rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder_holds_real : rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder_instance_real :
    let r := rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder
    let env : String → ℝ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" ∨ s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder, rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder_holds_complex : rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder_instance_complex :
    let r := rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder
    let env : String → ℂ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" ∨ s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewritingAtAnyInnerOrder, rubi04_05_04_02Rule042PowerOfLinearInCscTimesSinPowerTimesQuadraticInCscRewriting, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_sin]
  simp [Complex.mem_slitPlane_iff, Real.sin_pi_div_four]

def rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder : CalculusRule := { rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting with
  id := "integration.rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):43"
  conditions := [.int (.var "m")] }

theorem rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder.conditions
      rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder.body rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder.result
      rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder, rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "String" = String, env "a" = a, env "b" = b, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨M0, hi_m⟩ := hcs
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

theorem rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder_holds_real : rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder_instance_real :
    let r := rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder
    let env : String → ℝ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" ∨ s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder, rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder_holds_complex : rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder_instance_complex :
    let r := rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder
    let env : String → ℂ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" ∨ s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewritingAtAnyInnerOrder, rubi04_05_04_02Rule043PowerOfLinearInSecTimesCosPowerTimesQuadraticBinomialInSecRewriting, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_cos]
  simp [Complex.mem_slitPlane_iff, Real.cos_pi_div_four]

def rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder : CalculusRule := { rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting with
  id := "integration.rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.2 (a+b sec)^m (d sec)^n (A+B sec+C sec^2):44"
  conditions := [.int (.var "m")] }

theorem rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder.conditions
      rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder.body rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder.result
      rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder.integrals := by
  intro env hcs t hF
  simp [rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder, rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "String" = String, env "a" = a, env "b" = b, env
    "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  obtain ⟨M0, hi_m⟩ := hcs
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

theorem rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder_holds_real : rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder.HoldsForAllExponents .real :=
  rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder_instance_real :
    let r := rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder
    let env : String → ℝ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" ∨ s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder, rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder_holds_complex : rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder_instance_complex :
    let r := rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder
    let env : String → ℂ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" ∨ s = "b" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewritingAtAnyInnerOrder, rubi04_05_04_02Rule044PowerOfLinearInCscTimesSinPowerTimesQuadraticBinomialInCscRewriting, List.mem_singleton, forall_eq]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_sin]
  simp [Complex.mem_slitPlane_iff, Real.sin_pi_div_four]

end

end OSR.Rubi
