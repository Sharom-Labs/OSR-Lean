module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules013To029WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules068To075WithPowersOfXAndQuadraticBinomialByReduction
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # The arctanh/arccoth reductions over a squared quadratic

The quadratic must remain proportional to `1 - (c*x)^2`. The sign of the
order is irrelevant: the primitive uses its successor and requires a nonzero
constant denominator.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Keep only the quadratic relation and the nonzero constant denominator. -/
def rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest : CalculusRule :=
  { rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction with
    id := rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction.id ++ "WithoutOrderTest"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:29"
    description := "The reduction without a sign test on the order"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.conditions
      rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.body rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.result
      rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest, rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbai] with x hba hbb hbc hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbc1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbc0 (by rw [h]; simp)
    have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v))
    hd2.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + 1) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p * (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbai hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W3 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_real : rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.HoldsForAllExponents .real :=
  rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_complex : rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Keep only the quadratic relation and the nonzero constant denominator. -/
def rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest : CalculusRule :=
  { rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction with
    id := rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction.id ++ "WithoutOrderTest"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:62"
    description := "The reduction without a sign test on the order"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.var "p") (.int 2))) (.int 0)] }

theorem rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.conditions
      rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.body rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.result
      rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest, rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (((¬b = 0 ∧ ¬c = 0) ∧ ¬d = 0) ∧ ¬p + 1 = 0) ∧ ¬d + (-(c ^ 2 * d)) * x ^
    2 = 0 ∨ P.powDefined (b * c * d * (p + 1) * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, (((¬b ^ 2 = 0 ∧ ¬(-(c ^ 2 * d)) = 0) ∧ ¬p + 1 = 0) ∧ ¬p + 2 = 0) ∧ ¬d +
    (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined (b ^ 2 * (-(c ^ 2 * d)) * (p + 1) * (p + 2) *
    (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind)))).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p * (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 2) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p * (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 2) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W3 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by
    field_simp
    ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : p + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz5
  grind

theorem rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_real : rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.HoldsForAllExponents .real :=
  rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_complex : rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Keep only the quadratic relation and the nonzero constant denominator. -/
def rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest : CalculusRule :=
  { rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction with
    id := rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction.id ++ "WithoutOrderTest"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m:73"
    description := "The reduction without a sign test on the order"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.conditions
      rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.body rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.result
      rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest, rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬c ^ 2 = 0 ∧ ¬d = 0) ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * c ^ 2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbai] with x hba hbb hbc hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbc1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbc0 (by rw [h]; simp)
    have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add
    (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh
    (c * v)) hbb.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind)))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + 1) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p * (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbai hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W3 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_real : rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.HoldsForAllExponents .real :=
  rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_complex : rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Keep only the quadratic relation and the nonzero constant denominator. -/
def rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest : CalculusRule :=
  { rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction with
    id := rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction.id ++ "WithoutOrderTest"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:66"
    description := "The reduction without a sign test on the order"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.pow (.var "c") (.int 3))) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.conditions
      rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.body rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.result
      rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest, rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬c ^ 2 = 0 ∧ ¬d = 0) ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * c ^ 2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹))
    hd2.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_neg).fun_add (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind)))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p / (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p * (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W3 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by
    field_simp
    ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz5
  grind

theorem rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_real : rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.HoldsForAllExponents .real :=
  rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_complex : rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

noncomputable def orderTestSquaredPoleSample : String → ℝ
  | "a" => 4
  | "b" => 2
  | "d" => 3
  | "e" => -3
  | "p" => -(1 / 2)
  | _ => 1

private theorem artanh_half_pos_at_squared_pole : 0 < Real.artanh (1 / 2) := by
  rw [Real.artanh_eq_half_log (show (1 / 2 : ℝ) ∈ Set.Icc (-1) 1 by constructor <;> norm_num)]
  norm_num
  positivity

theorem rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_instance :
    (∀ c ∈ rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real orderTestSquaredPoleSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update orderTestSquaredPoleSample "x" (1 / 2)) rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.body ∧
    ¬ (∀ c ∈ rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real orderTestSquaredPoleSample c) := by
  have hp : (0 : ℝ) < 4 + 2 * Real.artanh (1 / 2) := by have := artanh_half_pos_at_squared_pole; positivity
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest, rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction, orderTestSquaredPoleSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update,
      FieldInterpretation.real, PowerExtension.real]
  exact Or.inl hp

theorem rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_instance :
    (∀ c ∈ rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real orderTestSquaredPoleSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update orderTestSquaredPoleSample "x" 2) rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.body ∧
    ¬ (∀ c ∈ rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real orderTestSquaredPoleSample c) := by
  have hp : (0 : ℝ) < 4 + 2 * Real.artanh (1 / 2) := by have := artanh_half_pos_at_squared_pole; positivity
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest, rubi07_03_04Rule070XTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction, orderTestSquaredPoleSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update,
      FieldInterpretation.real, PowerExtension.real]
  exact Or.inl hp

theorem rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest_instance :
    (∀ c ∈ rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real orderTestSquaredPoleSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update orderTestSquaredPoleSample "x" (1 / 2)) rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest.body ∧
    ¬ (∀ c ∈ rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real orderTestSquaredPoleSample c) := by
  have hp : (0 : ℝ) < 4 + 2 * Real.artanh (1 / 2) := by have := artanh_half_pos_at_squared_pole; positivity
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderTest, rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction, orderTestSquaredPoleSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update,
      FieldInterpretation.real, PowerExtension.real]
  exact Or.inl hp

theorem rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest_instance :
    (∀ c ∈ rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real orderTestSquaredPoleSample c) ∧
    DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update orderTestSquaredPoleSample "x" 2) rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest.body ∧
    ¬ (∀ c ∈ rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real orderTestSquaredPoleSample c) := by
  have hp : (0 : ℝ) < 4 + 2 * Real.artanh (1 / 2) := by have := artanh_half_pos_at_squared_pole; positivity
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderTest, rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction, orderTestSquaredPoleSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Function.update,
      FieldInterpretation.real, PowerExtension.real]
  exact Or.inl hp

end OSR.Rubi
