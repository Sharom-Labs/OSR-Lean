module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_04_01.StatedRules001To027
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Quadratic reciprocal-trig rewrites at arbitrary power orders -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

def rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder : CalculusRule := { rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting with
  id := "integration.rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):24"
  conditions := [] }

theorem rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder.conditions
      rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder.body rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder.result
      rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder.integrals := by
  intro env _ t hF
  simp [rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder, rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.cos (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.cos (e + f * t)) (m + (-2)) = P.pow (b * I.cos (e + f * t)) m /
    (b * I.cos (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.sec_eq] at *
  generalize P.pow (b * I.cos (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.cos (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder_holds_real : rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder_instance_real :
    let r := rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder
    let env : String → ℝ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder, rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting, List.not_mem_nil]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real]

theorem rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder_holds_complex : rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder_instance_complex :
    let r := rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder
    let env : String → ℂ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewritingAtAnyOrder, rubi04_05_04_01Rule024CosPowerTimesQuadraticInSecRewriting, List.not_mem_nil]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_cos]
  simp [Complex.mem_slitPlane_iff, Real.cos_pi_div_four]

def rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder : CalculusRule := { rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting with
  id := "integration.rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):25"
  conditions := [] }

theorem rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder.conditions
      rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder.body rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder.result
      rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder.integrals := by
  intro env _ t hF
  simp [rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder, rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csc_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (m + (-2)) = P.pow (b * I.sin (e + f * t)) m /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.csc_eq] at *
  generalize P.pow (b * I.sin (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder_holds_real : rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder_instance_real :
    let r := rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder
    let env : String → ℝ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder, rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting, List.not_mem_nil]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real]

theorem rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder_holds_complex : rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder_instance_complex :
    let r := rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder
    let env : String → ℂ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewritingAtAnyOrder, rubi04_05_04_01Rule025SinPowerTimesQuadraticInCscRewriting, List.not_mem_nil]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_sin]
  simp [Complex.mem_slitPlane_iff, Real.sin_pi_div_four]

def rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder : CalculusRule := { rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewriting with
  id := "integration.rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):26"
  conditions := [] }

theorem rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder.conditions
      rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder.body rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder.result
      rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder.integrals := by
  intro env _ t hF
  simp [rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder, rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.sec_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.cos (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.cos (e + f * t)) (m + (-2)) = P.pow (b * I.cos (e + f * t)) m /
    (b * I.cos (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.sec_eq] at *
  generalize P.pow (b * I.cos (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.cos (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder_holds_real : rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder_instance_real :
    let r := rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder
    let env : String → ℝ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder, rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewriting, List.not_mem_nil]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real]

theorem rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder_holds_complex : rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder_instance_complex :
    let r := rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder
    let env : String → ℂ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewritingAtAnyOrder, rubi04_05_04_01Rule026CosPowerTimesQuadraticBinomialInSecRewriting, List.not_mem_nil]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_cos]
  simp [Complex.mem_slitPlane_iff, Real.cos_pi_div_four]

def rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder : CalculusRule := { rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewriting with
  id := "integration.rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2):27"
  conditions := [] }

theorem rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder.conditions
      rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder.body rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder.result
      rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder.integrals := by
  intro env _ t hF
  simp [rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder, rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.csc_ne _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (b * I.sin (e + f * t)) (m + (-2)) = P.pow (b * I.sin (e + f * t)) m /
    (b * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  simp only [fc.csc_eq] at *
  generalize P.pow (b * I.sin (e + f * t)) (m + (-2)) = W1 at *
  generalize P.pow (b * I.sin (e + f * t)) m = W2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_b : b ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_holds_real : rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_instance_real :
    let r := rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder
    let env : String → ℝ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder, rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewriting, List.not_mem_nil]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real]

theorem rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_holds_complex : rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_instance_complex :
    let r := rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder
    let env : String → ℂ := fun s =>
      if s = "e" then (Real.pi / 4 : ℝ) else if s = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder, rubi04_05_04_01Rule027SinPowerTimesQuadraticBinomialInCscRewriting, List.not_mem_nil]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]
  have hangle : (Real.pi : ℂ) / 4 = ↑(Real.pi / 4) := by push_cast; ring
  rw [hangle, ← Complex.ofReal_sin]
  simp [Complex.mem_slitPlane_iff, Real.sin_pi_div_four]

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder : CalculusRule := { rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting with
  id := "integration.rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:4 Trig functions/4.5 Secant/4.5.4.1 (a+b sec)^m (A+B sec+C sec^2).m:4"
  conditions := [] }

theorem rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_holds_of_laws (L : InterpretationLaws I P) (W : PowerIdentities I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder.conditions rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder.body rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder.result
      rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env _ x hF => ?_
  simp only [rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder, rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_ofNat, IsEmpty.forall_iff] at hF ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "A" = A, env "C" = C at *
  obtain ⟨⟨hC, hP⟩, -⟩ := hF
  have S0 := L.fn.csc_ne _ hC
  have hcsc := L.fn.csc_eq (e + f * x)
  obtain ⟨hd, hv⟩ := W.inv _ _ hP
  rw [hcsc, inv_inv] at hd hv
  have hp := L.shift (v := I.sin (e + f * x)) (e := m + 2)
    (r := (P.pow (I.sin (e + f * x)) (-m))⁻¹ * (I.sin (e + f * x)) ^ 2)
    (-1) 2 hd rfl (by push_cast; ring) (by simp)
  refine ⟨⟨hp.1, L.pow_ne hp.1⟩, ?_⟩
  rw [hp.2, hcsc, ← hv]
  have hv0 := L.pow_ne hd
  generalize P.pow (I.sin (e + f * x)) (-m) = V at *
  generalize I.sin (e + f * x) = S at *
  field_simp
  ring

theorem rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_holds_real : rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder.HoldsForAllExponents .real :=
  rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_holds_of_laws InterpretationLaws.real (PowerIdentities.realWithHeads _)

theorem rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_instance_real :
    let r := rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder
    let env : String → ℝ := fun s =>
      if s = "e" then (Real.pi / 2 : ℝ) else if s = "x" then 0 else if s = "m" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder, rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting, List.not_mem_nil]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real, RealFunctions.csc, Real.sin_pi_div_two]

theorem rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_holds_complex : rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_holds_of_laws InterpretationLaws.complex (PowerIdentities.complexWithHeads _)

theorem rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder_instance_complex :
    let r := rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder
    let env : String → ℂ := fun s =>
      if s = "e" then (Real.pi / 2 : ℝ) else if s = "x" then 0 else if s = "m" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewritingAtAnyOrder, rubi04_05_04_01Rule004CscPowerTimesQuadraticBinomialInCscRewriting, List.not_mem_nil]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex, ComplexFunctions.csc, Complex.sin_pi_div_two, Complex.mem_slitPlane_iff]

end

end OSR.Rubi
