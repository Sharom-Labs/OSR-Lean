module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules068To075WithPowersOfXAndQuadraticBinomialByReduction
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules076To082OfXPowerAndQuadraticBinomialPowerByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Linked quadratic recurrences with the actual divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem link (c d x : 𝕜) :
    d + (-(c ^ 2 * d)) * x ^ 2 = d * (1 + (-(c ^ 2 * x ^ 2))) := by ring

private theorem link_ne_zero {c d x : 𝕜} (h : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0) : d ≠ 0 :=
  left_ne_zero_of_mul (link c d x ▸ h)

private theorem square_ne_zero' {x : 𝕜} (h : x ^ 2 ≠ 0) : x ≠ 0 :=
  fun h0 => h (by simp [h0])

variable [CharZero 𝕜]

/-- Keep the coefficient relations and the nonzero divisors; drop the recursion order. -/
def rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01 with
    id := "integration.rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons"
    description := "Use the linked quadratic recurrence without order comparisons"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

private theorem rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.conditions
      rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.body rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.result
      rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons, rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, hn2⟩, hn4⟩ := hcs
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
  have hn3 := link_ne_zero (square_ne_zero' hbc0)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero _ hn2
  have hdSq : d ^ 2 ≠ 0 := pow_ne_zero _ hn3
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
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa2, link] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real : rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts : rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_complex : rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- Use the same recurrence for this source occurrence. -/
def rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons with
    id := "integration.rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderComparisons"
    legacyId := rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction.legacyId
    provenance := rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReduction.provenance }

theorem rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderComparisons_holds_real : rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real

theorem rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderComparisons_holds_complex : rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionWithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- Use the same recurrence for this source occurrence. -/
def rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyWithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons with
    id := "integration.rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyWithoutOrderComparisons"
    legacyId := rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy.legacyId
    provenance := rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy.provenance }

theorem rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyWithoutOrderComparisons_holds_real : rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyWithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real

theorem rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyWithoutOrderComparisons_holds_complex : rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyWithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule073XSquaredTimesPowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- Keep the coefficient relations and the nonzero divisors; drop the recursion order. -/
def rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01 with
    id := "integration.rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons"
    description := "Use the linked quadratic recurrence without order comparisons"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .ne (.app2 .mul (.var "b") (.app2 .add (.var "p") (.int 1))) (.int 0)] }

private theorem rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.conditions
      rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.body rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.result
      rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons, rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1, hn4⟩ := hcs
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
  have hn3 := link_ne_zero (square_ne_zero' hbd0)
  have hn2 : c ≠ 0 := hbaa0
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  have hc3 : c ^ 3 ≠ 0 := pow_ne_zero _ hn2
  have hdSq : d ^ 2 ≠ 0 := pow_ne_zero _ hn3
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
  simp only [hfa1, link] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz5
  grind

theorem rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real : rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts : rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_complex : rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- Use the same recurrence for this source occurrence. -/
def rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons with
    id := "integration.rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderComparisons"
    legacyId := rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction.legacyId
    provenance := rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReduction.provenance }

theorem rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderComparisons_holds_real : rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real

theorem rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderComparisons_holds_complex : rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionWithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule074XSquaredTimesPowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- Keep the coefficient relations and the nonzero divisors; drop the recursion order. -/
def rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01 with
    id := "integration.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons"
    description := "Use the linked quadratic recurrence without order comparisons"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
      .ne (.app2 .mul (.var "c") (.var "m")) (.int 0)] }

private theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.conditions
      rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.body rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.result
      rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons, rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hn1, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hn2 := link_ne_zero hbb0
  have hmSq : m ^ 2 ≠ 0 := pow_ne_zero _ hn3
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbci hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa2, link] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_complex : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- Use the same recurrence for this source occurrence. -/
def rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons with
    id := "integration.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons"
    legacyId := rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReduction.legacyId
    provenance := rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReduction.provenance }

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons_holds_real : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons_holds_complex : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionWithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- Use the same recurrence for this source occurrence. -/
def rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons with
    id := "integration.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderComparisons"
    legacyId := rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy.legacyId
    provenance := rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy.provenance }

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderComparisons_holds_real : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderComparisons_holds_complex : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyWithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- Keep the coefficient relations and the nonzero divisors; drop the recursion order. -/
def rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01 with
    id := "integration.rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons"
    description := "Use the linked quadratic recurrence without order comparisons"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
      .ne (.app2 .mul (.var "c") (.var "m")) (.int 0)] }

private theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.conditions
      rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.body rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.result
      rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons, rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, hn1, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hn2 := link_ne_zero hbb0
  have hmSq : m ^ 2 ≠ 0 := pow_ne_zero _ hn3
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hd4.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd5.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-2)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp5 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hba hbb hbc hbd hbci hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W4 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W5 at *
  generalize P.pow (f * t) (m + (-1)) = W6 at *
  generalize P.pow (f * t) (m + (-2)) = W7 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) m = W8 at *
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa2, link] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real : rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts : rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_complex : rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- Use the same recurrence for this source occurrence. -/
def rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons with
    id := "integration.rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderComparisons"
    legacyId := rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.legacyId
    provenance := rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.provenance }

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderComparisons_holds_real : rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderComparisons_holds_complex : rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionWithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

/-- Use the same recurrence for this source occurrence. -/
def rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons with
    id := "integration.rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderComparisons"
    legacyId := rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.legacyId
    provenance := rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.provenance }

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderComparisons_holds_real : rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderComparisons.HoldsForAllExponents .real :=
  rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_real

theorem rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderComparisons_holds_complex : rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyWithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule077XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01WithoutOrderComparisons_holds_off_all_cuts

omit [CharZero 𝕜] in
private theorem inverse_square_difference {z : 𝕜} (hz : z ≠ 0) :
    1 - z⁻¹ ^ 2 = (z - 1) * (z + 1) / z ^ 2 := by
  field_simp
  ring

omit [CharZero 𝕜] in
private theorem inverse_square_difference_ne {z : 𝕜} (hz : z ≠ 0) (h : 1 - z⁻¹ ^ 2 ≠ 0) :
    z - 1 ≠ 0 ∧ z + 1 ≠ 0 := by
  rw [inverse_square_difference hz] at h
  exact mul_ne_zero_iff.mp (fun h0 => h (by simp [h0]))

variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The reciprocal argument guarantees a nonzero scale; only the exponent divisor is tested. -/
def rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction with
    id := "integration.rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons"
    description := "Use the linked quadratic recurrence for an arccoth argument without order comparisons"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
      .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

private theorem rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons.conditions rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons.body rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons.result rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons, rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction, Toolkit.productExpression,
      powerExpression, Toolkit.sumExpression,
      Section07_03_04.hyperbolicArctangentExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c at *
  obtain ⟨hq1, hq2, hqNe⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq2
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2 *
      (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1 + -1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 2) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn2 := link_ne_zero (L.pow.ne_zero _ _ H2)
  have hn3 : q + 1 ≠ 0 := hqNe
  have hn4 : c * d * ((-1) * 2 * (q + 1)) ^ 2 ≠ 0 := by
    rw [show c * d * ((-1) * 2 * (q + 1)) ^ 2 = 4 * c * d * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  have hn5 : c ^ 2 * d * ((-1) * 2 * (q + 1)) ≠ 0 := by
    rw [show c ^ 2 * d * ((-1) * 2 * (q + 1)) = (-2) * d * (q + 1) * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (pow_ne_zero _ hn1)
  refine ⟨⟨⟨hp6.1, hp1.1⟩, H3, H4⟩, ⟨⟨⟨⟨⟨H1, hp1.1⟩, hn4⟩, ⟨⟨hp2.1, hp1.1⟩, H3, H4⟩, hn5⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H4 rfl⟩, ?_⟩
  have hn6 : f ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hn7 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination f * h)
  obtain ⟨hn8, hn9⟩ := inverse_square_difference_ne (mul_ne_zero hn1 hn7)
    (ic.arctanh_ne _ H4)
  have hn10 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    simpa [sub_eq_add_neg] using ic.arctanh_ne _ H4
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X1 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X2 at *
  generalize I.fn .arctanh (c * x)⁻¹ = X3 at *
  generalize eD1 : 1 + -(c * x)⁻¹ ^ 2 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons_holds_real : rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons.HoldsForAllExponents .real := rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons_holds_complex : rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReductionWithoutOrderComparisons_holds_of_laws InterpretationLaws.complex .complex

/-- The reciprocal argument guarantees a nonzero scale; only the exponent divisor is tested. -/
def rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons : CalculusRule :=
  { rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction with
    id := "integration.rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons"
    description := "Use the linked quadratic recurrence for an arccoth argument without order comparisons"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
      .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

private theorem rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons.conditions rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons.body rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons.result rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons, rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, Toolkit.productExpression,
      powerExpression, Toolkit.sumExpression,
      Section07_03_04.hyperbolicArctangentExpression, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
      String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
      ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and,
      false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
      Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, hq2, hqNe⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain rfl : m = (-1) * 2 * (q + 1) := by linear_combination hq2
  obtain ⟨⟨H1, H2⟩, ⟨H3, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q * (d + (-(c ^ 2 * d)) * x ^ 2)) 1 1 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1) (r := P.pow (f * x) ((-1) * 2 *
      (q + 1)) * (f * x)⁻¹) 1 (-1) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := q + 1 + -1) (r := P.pow (d +
      (-(c ^ 2 * d)) * x ^ 2) q) 1 0 H2 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 1 + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 1 + -1) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * (a + b * I.fn .arctanh (c * x)⁻¹)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.shift (v := a + b * I.fn .arctanh (c * x)⁻¹) (e := p + -1 * 2) (r := P.pow
      (a + b * I.fn .arctanh (c * x)⁻¹) p * ((a + b * I.fn .arctanh (c * x)⁻¹) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := f * x) (e := ((-1) * 2 * (q + 1)) + -1 * 2) (r := P.pow (f * x)
      ((-1) * 2 * (q + 1)) * ((f * x) ^ 2)⁻¹) 1 (-2) H1 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn1 : c ≠ 0 := fun h => H3 (by linear_combination x * h)
  have hn2 := link_ne_zero (L.pow.ne_zero _ _ H2)
  have hn3 : q + 1 ≠ 0 := hqNe
  have hn4 : c * d * ((-1) * 2 * (q + 1)) ^ 2 ≠ 0 := by
    rw [show c * d * ((-1) * 2 * (q + 1)) ^ 2 = 4 * c * d * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)) (pow_ne_zero _ hn3)
  have hn5 : c ^ 2 * d * ((-1) * 2 * (q + 1)) ≠ 0 := by
    rw [show c ^ 2 * d * ((-1) * 2 * (q + 1)) = (-2) * d * (q + 1) * c ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn3)) (pow_ne_zero _ hn1)
  have hn6 : ((-1) * 2 * (q + 1)) ^ 2 ≠ 0 := by
    rw [show ((-1) * 2 * (q + 1)) ^ 2 = 4 * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn3)
  refine ⟨⟨⟨⟨H1, H2⟩, ⟨H3, H4⟩, hp9.1⟩, ⟨hp10.1, hp1.1⟩, ⟨H3, H4⟩, H5⟩, ⟨⟨⟨⟨⟨⟨⟨H1, hp1.1⟩, ⟨H3,
      H4⟩, hp2.1⟩, hn4⟩, ⟨⟨hp3.1, hp1.1⟩, ⟨H3, H4⟩, H5⟩, hn5⟩, hn6⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H4 rfl, fun _ => FunctionHasDerivativeAt.arctanh ic H4 rfl⟩, ?_⟩
  have hn7 : f ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hn8 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination f * h)
  have hx1 : a + b * I.fn .arctanh (c * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H5)
  obtain ⟨hn9, hn10⟩ := inverse_square_difference_ne (mul_ne_zero hn1 hn8)
    (ic.arctanh_ne _ H4)
  have hn11 : 1 + -(c * x)⁻¹ ^ 2 ≠ 0 := by
    simpa [sub_eq_add_neg] using ic.arctanh_ne _ H4
  generalize I.fn .arctanh (c * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize P.pow (f * x) ((-1) * 2 * (q + 1)) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(c * x)⁻¹ ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons_holds_real : rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons.HoldsForAllExponents .real := rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons_holds_complex : rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReductionWithoutOrderComparisons_holds_of_laws InterpretationLaws.complex .complex

end OSR.Rubi
