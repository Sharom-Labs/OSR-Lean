module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter07.Section07_02_01.StatedRules001To003
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Lowering and raising the power of a shifted arccosh with no order test -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The lowering recurrence uses only the domain of the input power. -/
def rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest : CalculusRule :=
  { rubi07_02_01Rule001PowerOfLinearInArccoshReduction with
    id := "integration.rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest"
    description := "Lower the order by one without a positivity test"
    conditions := [] }

/-- The raising recurrence keeps the nonzero denominator and drops the order comparison. -/
def rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator : CalculusRule :=
  { rubi07_02_01Rule002PowerOfLinearInArccoshReduction with
    id := "integration.rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator"
    description := "Raise the order by one whenever the recurrence denominator is nonzero"
    conditions := [.ne (.app2 .mul (.var "b")
      (.app2 .add (.var "n") (.int 1))) (.int 0)] }

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest.conditions
      rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest.body rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest.result
      rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest.integrals := by
  intro env hcs t hF
  simp [rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest, rubi07_02_01Rule001PowerOfLinearInArccoshReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hban := chc.eventually_sqrt_factors_defined_ne_zero ic hba
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne_zero_of_root_ne_zero hbar4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbar2, hbas2, hbar4, hbas4] with x hba hbb hbar2 hbas2 hbar4 hbas4
    have hbb0 := K.ne_zero _ _ hbb
    have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2
    have hbas40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n / (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbar2 hbas2 hbar4 hbas4 hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz2 : a + b * z1 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest_holds_real : rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest.HoldsForAllExponents .real :=
  rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest_holds_complex : rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_01Rule001PowerOfLinearInArccoshReductionWithoutOrderTest_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

variable [CharZero 𝕜]

private theorem rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator.conditions
      rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator.body rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator.result
      rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator.integrals := by
  intro env hcs t hF
  simp [rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator, rubi07_02_01Rule002PowerOfLinearInArccoshReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn3⟩ := hcs
  have hn2 : c ≠ 0 := by
    rintro rfl
    exact chc.zero (by simpa using hba.self_of_nhds)
  have hban := chc.eventually_sqrt_factors_defined_ne_zero ic hba
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hban.1.mono fun _ h => h.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hban.2.mono fun _ h => Or.inl h.1
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hban.1.mono fun _ h => h.2
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h.2
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne_zero_of_root_ne_zero hbar4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbar2, hbas2, hbar4, hbas4] with x hba hbb hbar2 hbas2 hbar4 hbas4
    have hbb0 := K.ne_zero _ _ hbb
    have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2
    have hbas40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => 1 + c * v) (ic.root _ hbar4.self_of_nhds hbas4u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => -1 + c * v) (ic.root _ hbar2.self_of_nhds hbas2u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hba.self_of_nhds hbas2u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n * (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbar2 hbas2 hbar4 hbas4 hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator_holds_real : rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator.HoldsForAllExponents .real :=
  rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real


theorem rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator_holds_complex : rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_01Rule002PowerOfLinearInArccoshReductionWithNonzeroRaisingDenominator_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

end OSR.Rubi
