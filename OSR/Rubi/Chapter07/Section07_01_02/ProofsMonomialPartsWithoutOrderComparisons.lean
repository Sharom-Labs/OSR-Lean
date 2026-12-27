module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_02.ProofsRule002XPowerTimesPowerOfLinearInArcsinhReduction
public import OSR.Rubi.Chapter07.Section07_01_02.ProofsRule005XPowerTimesPowerOfLinearInArcsinhReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Monomial integration by parts for inverse hyperbolic powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Integrate the monomial by parts when its raised exponent is nonzero. -/
def rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor : CalculusRule :=
  { rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate with
    id := "integration.rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor"
    description := "Integrate the monomial by parts when its raised exponent is nonzero"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor.conditions
      rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor.body rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor.result
      rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor.integrals := by
  intro env hcs t hF
  simp [rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor, rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hn1 : d ≠ 0 := (mul_ne_zero_iff.mp hba0).1
  have hn3 : d * (m + 1) ≠ 0 := mul_ne_zero hn1 hcs
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n / (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor_holds_real : rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor.HoldsForAllExponents .real :=
  rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor_holds_off_all_cuts : rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor.HoldsOffAllCuts .complex :=
  rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor_holds_complex : rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor_holds_off_all_cuts

/-- The same monomial recurrence for the versioned source entry. -/
def rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor : CalculusRule :=
  { rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor with
    id := "integration.rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor"
    legacyId := rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReduction.legacyId
    provenance := rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReduction.provenance }

theorem rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor_holds_real : rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.HoldsForAllExponents .real :=
  rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor_holds_real

theorem rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor_holds_complex : rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_02Rule002XPowerTimesPowerOfLinearInArcsinhReductionListCopyWithNonzeroMonomialDivisor_holds_off_all_cuts

/-- Integrate the monomial by parts when its raised exponent is nonzero. -/
def rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor : CalculusRule :=
  { rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction with
    id := "integration.rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor"
    description := "Integrate the monomial by parts when its raised exponent is nonzero"
    conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

omit [CharZero 𝕜] in
private theorem rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.conditions
      rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.body rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.result
      rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.integrals := by
  intro env hcs t hF
  simp [rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor, rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := hcs
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n / (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor_holds_real : rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.HoldsForAllExponents .real :=
  rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor_holds_complex : rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_02Rule003XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroMonomialDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Raise the inverse hyperbolic power by integration by parts when its divisor is nonzero. -/
def rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor : CalculusRule :=
  { rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate with
    id := "integration.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor"
    description := "Raise the inverse hyperbolic power by integration by parts when its divisor is nonzero"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)] }

private theorem rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor.conditions
      rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor.body rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor.result
      rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor.integrals := by
  intro env hcs t hF
  simp [rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor, rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hcs
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n * (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbr3 hbbs3 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t (m + 1) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz3 : a + b * z2 = z3 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor_holds_real : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor.HoldsForAllExponents .real :=
  rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor_holds_complex : rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionWithNonzeroRaisingDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
