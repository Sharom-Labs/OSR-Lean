module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter07.Section07_01_01.StatedRules001To003
import OSR.FractionalPower.Functions
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Lowering and raising the power of a shifted arcsinh with no order test -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The lowering recurrence uses only the domain of the input power. -/
def rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest : CalculusRule :=
  { rubi07_01_01Rule001PowerOfLinearInArcsinhReduction with
    id := "integration.rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest"
    description := "Lower the order by one without a positivity test"
    conditions := [] }

/-- The raising recurrence keeps the nonzero denominator and drops the order comparison. -/
def rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator : CalculusRule :=
  { rubi07_01_01Rule002PowerOfLinearInArcsinhReduction with
    id := "integration.rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator"
    description := "Raise the order by one whenever the recurrence denominator is nonzero"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
      (.app2 .add (.var "n") (.int 1))) (.int 0)] }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest.conditions
      rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest.body rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest.result
      rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest.integrals := by
  intro env hcs t hF
  simp [rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest, rubi07_01_01Rule001PowerOfLinearInArcsinhReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hban := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hba (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbar2, hbas2] with x hba hbb hbar2 hbas2
    have hbb0 := K.ne_zero _ _ hbb
    have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hba.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n / (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbar2 hbas2 hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest_holds_real : rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest.HoldsForAllExponents .real :=
  rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest_holds_complex : rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_01Rule001PowerOfLinearInArcsinhReductionWithoutOrderTest_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

variable [CharZero 𝕜]

private theorem rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator.conditions
      rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator.body rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator.result
      rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator.integrals := by
  intro env hcs t hF
  simp [rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator, rubi07_01_01Rule002PowerOfLinearInArcsinhReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hcs
  have hban := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hba (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbar2, hbas2] with x hba hbb hbar2 hbas2
    have hbb0 := K.ne_zero _ _ hbb
    have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbar2.self_of_nhds hbas2u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hba.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n * (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbar2 hbas2 hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator_holds_real : rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator.HoldsForAllExponents .real :=
  rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator_holds_off_all_cuts : rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator.HoldsOffAllCuts .complex :=
  rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator_holds_complex : rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator_holds_off_all_cuts

/-- The same recurrence for the list entry, retaining its source identifier. -/
def rubi07_01_01Rule002PowerOfLinearInArcsinhReductionListCopyWithNonzeroRaisingDenominator : CalculusRule :=
  { rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator with
    id := "integration.rubi07_01_01Rule002PowerOfLinearInArcsinhReductionListCopyWithNonzeroRaisingDenominator"
    legacyId := rubi07_01_01Rule002PowerOfLinearInArcsinhReductionListCopy.legacyId
    provenance := rubi07_01_01Rule002PowerOfLinearInArcsinhReductionListCopy.provenance }

theorem rubi07_01_01Rule002PowerOfLinearInArcsinhReductionListCopyWithNonzeroRaisingDenominator_holds_real :
    rubi07_01_01Rule002PowerOfLinearInArcsinhReductionListCopyWithNonzeroRaisingDenominator.HoldsForAllExponents .real :=
  rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator_holds_real

theorem rubi07_01_01Rule002PowerOfLinearInArcsinhReductionListCopyWithNonzeroRaisingDenominator_holds_complex :
    rubi07_01_01Rule002PowerOfLinearInArcsinhReductionListCopyWithNonzeroRaisingDenominator.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_01Rule002PowerOfLinearInArcsinhReductionWithNonzeroRaisingDenominator_holds_off_all_cuts

end OSR.Rubi
