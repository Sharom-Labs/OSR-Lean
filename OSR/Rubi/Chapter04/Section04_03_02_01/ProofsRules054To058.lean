module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.2.1 #52: splitting into two integrals. -/
theorem rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion.conditions
      rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion.body rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion.result
      rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hn2, hn3, -⟩ := hcs
  have hba0 := fc.tan_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.tan_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  simp only [fc.tan_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) m = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * (sn1 * cs1⁻¹) = z2 at *
  generalize hz4 : c + d * (sn1 * cs1⁻¹) = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2 hz4
  grind

theorem rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion_holds_real : rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion_holds_complex : rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule055PowerOfLinearInTanOverLinearInTanExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.3.2.1 #53: pulling the integer power through. -/
theorem rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting.conditions
      rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting.body rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting.result
      rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.tan_ne _ h
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h4] with x h
    intro h0
    exact K.ne_zero_of_ne_zero_or_powDefined_neg_one h (by rw [fc.tan_eq, h0]; simp)
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.fn .cot (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.cot_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .cot (e + f * x) = (a + b * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      d * I.fn .cot (e + f * x) = d * (I.tan (e + f * x))⁻¹ := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h5] with x s0 c0 h2x h5x
      first
        | exact fc.cot_of _ s0
        | (rw [e2 x s0 c0]; exact K.defined_of_eq_add_int ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq_pow_mul_zpow ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.tan (e + f * t))⁻¹) n = W at *
  generalize a + b * I.tan (e + f * t) = B1 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp

theorem rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting_holds_real : rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting_holds_complex : rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule057PowerOfLinearInTanTimesPowerOfOneOverTanRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.3.2.1 #54: pulling the integer power through. -/
theorem rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting.conditions
      rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting.body rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting.result
      rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.cot_ne _ h
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h4] with x h
    intro h0
    exact K.ne_zero_of_ne_zero_or_powDefined_neg_one h (by rw [fc.cot_eq, h0]; simp)
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.tan (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.tan_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.tan (e + f * x) = (a + b * I.fn .cot (e + f * x)) * I.tan (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      d * I.tan (e + f * x) = d * (I.fn .cot (e + f * x))⁻¹ := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
  simp only [K.pow_int]
  have n_d : d ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h5.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h5] with x s0 c0 h2x h5x
      first
        | exact fc.tan_of _ c0
        | (rw [e2 x s0 c0]; exact K.defined_of_eq_add_int ((-M0)) h5x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_d, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq_pow_mul_zpow ((-M0)) h5t (show n + (-(↑M0 : 𝕜)) = n + (((-M0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (d * (I.fn .cot (e + f * t))⁻¹) n = W at *
  generalize a + b * I.fn .cot (e + f * t) = B1 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg]
  field_simp

theorem rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting_holds_real : rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting_holds_complex : rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule058PowerOfLinearInCotTimesPowerOfOneOverCotRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_02_01Rule054ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule054ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion.conditions rubi04_03_02_01Rule054ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion.body rubi04_03_02_01Rule054ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion.result rubi04_03_02_01Rule054ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule054ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.tan (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.tan (e + f * x)) 2 * (a + b * I.tan (e + f * x))) 1 H8
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn2 : I.root (a + b * I.tan (e + f * x)) 2 * (c + d * I.tan (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.tan (e + f * x)) 2 * (c + d * I.tan (e + f * x)) = I.root
        (a + b * I.tan (e + f * x)) 2 * (c + d * I.tan (e + f * x)) by ring]
    exact mul_ne_zero ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))) (H10)
  refine ⟨⟨⟨H9, ⟨H9, hr1⟩, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, H9, ⟨⟨H9, hr1⟩, H9⟩, hn2⟩, ⟨H3,
      H3⟩, ?_⟩
  have hx1 : I.root (a + b * I.tan (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hs1 := L.root_sq _ hr1
  generalize I.tan (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  obtain rfl : a = -(b * X1) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : c ^ 2 + d ^ 2 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_03_02_01Rule054ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion_holds_real : rubi04_03_02_01Rule054ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .real := rubi04_03_02_01Rule054ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_03_02_01Rule054ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion_holds_complex : rubi04_03_02_01Rule054ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_02_01Rule054ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
