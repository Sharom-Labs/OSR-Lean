module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules001To012OfArctanhOrArccothOfBinomialPowerOrLinearInExp
public import OSR.Toolkit.LinearCombination
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.ReciprocalAffine

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (E : String → K)

theorem rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_real_integer_exponents : rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.Holds .real := Toolkit.mul_power_reciprocal_affine_holds _ .arctanh _

theorem rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_complex_integer_exponents : rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.Holds .complex := Toolkit.mul_power_reciprocal_affine_holds _ .arctanh _

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.conditions rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.body rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.result rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, hk_m] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    rcases hq : intValue? (env "c" + env "d" * w) with _ | q <;>
    simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hq] at hw ⊢ <;>
    first | (refine ⟨?_, ?_⟩ <;> first | tauto | linarith | (refine ⟨by tauto, ?_⟩; linarith)) | (constructor <;> first | tauto | linarith) | linarith
  · exact Eventually.of_forall fun w => by simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04.result) =
        fun w => 1 / 2 * Φ "I1" w - 1 / 2 * Φ "I2" w := by
      funext w; simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]; ring
    rw [hfun]
    refine ((hΦ1.const_mul (1 / 2)).sub (hΦ2.const_mul (1 / 2))).congr_deriv ?_
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" + env "d" * t) with _ | q <;>
    simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hq] at ht ⊢
    have h1 : -1 < env "a" + env "b" * env "f" ^ q := by tauto
    have h2 : env "a" + env "b" * env "f" ^ q < 1 := by tauto
    rw [Toolkit.artanh_eq_half_log_sub_half_log _ h1 h2, show 1 + env "a" + env "b" * env "f" ^ q = 1 + (env "a" + env "b" * env "f" ^ q) by ring,
      show 1 + -env "a" + -(env "b" * env "f" ^ q) = 1 - (env "a" + env "b" * env "f" ^ q) by ring]
    ring

theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion_holds_real_integer_exponents : rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.conditions rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.body rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.result rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, Defined, eval, FieldInterpretation.real, hk_m] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    rcases hq : intValue? (env "c" + env "d" * w) with _ | q <;>
    simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hq] at hw ⊢ <;>
    first | (refine ⟨?_, ?_⟩ <;> first | tauto | linarith | (refine ⟨by tauto, ?_⟩; linarith)) | (constructor <;> first | tauto | linarith) | linarith
  · exact Eventually.of_forall fun w => by simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
  · simp only [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.result) =
        fun w => 1 / 2 * Φ "I1" w - 1 / 2 * Φ "I2" w := by
      funext w; simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]; ring
    rw [hfun]
    refine ((hΦ1.const_mul (1 / 2)).sub (hΦ2.const_mul (1 / 2))).congr_deriv ?_
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" + env "d" * t) with _ | q <;>
    simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, Defined, eval, FieldInterpretation.real, i2, im1, hk_m, hq] at ht ⊢
    have h1 : -1 < env "a" + env "b" * env "f" ^ q := by tauto
    have h2 : env "a" + env "b" * env "f" ^ q < 1 := by tauto
    rw [Toolkit.artanh_eq_half_log_sub_half_log _ h1 h2, show 1 + env "a" + env "b" * env "f" ^ q = 1 + (env "a" + env "b" * env "f" ^ q) by ring,
      show 1 + -env "a" + -(env "b" * env "f" ^ q) = 1 - (env "a" + env "b" * env "f" ^ q) by ring]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.7 #9: splitting into two integrals. -/
theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (iv : InverseFunctionValueLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.conditions
      rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.body rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.result
      rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.integrals := by
  intro env hcs t hF
  simp [rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow f (c + d * x)) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow f (c + d * x)) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hla : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + a + b * P.pow f (c + d * x)) := hbc.mono fun x h => by
    have h := (iv.arctanh_ln _ h).1
    rwa [show 1 + (a + b * P.pow f (c + d * x)) = 1 + a + b * P.pow f (c + d * x) by ring] at h
  have hlb : ∀ᶠ x in 𝓝 t, I.lnDefined (1 + -a + -(b * P.pow f (c + d * x))) := hbc.mono fun x h =>
    by
    have h := (iv.arctanh_ln _ h).2.1
    rwa [show 1 + -(a + b * P.pow f (c + d * x)) = 1 + -a + -(b * P.pow f (c + d * x)) by ring] at h
  have hlc := (iv.arctanh_ln _ hbc.self_of_nhds).2.2
  have hld : 1 + (a + b * P.pow f (c + d * t)) = 1 + a + b * P.pow f (c + d * t) := by ring
  have hle : 1 + -(a + b * P.pow f (c + d * t)) = 1 + -a + -(b * P.pow f (c + d * t)) := by ring
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  rw [hlc, hld, hle]
  ring

theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion_holds_real : rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.HoldsForAllExponents .real :=
  rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real InverseFunctionValueLaws.real StrictOrderLaws.real

theorem rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion_holds_complex : rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["f"] ["c", "d"] (by decide) <|
  rubi07_03_07Rule009XPowerTimesArctanhOfLinearInExpExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    InverseFunctionValueLaws.complex StrictOrderLaws.complex

/-- 7.3.7 #12: rewriting as another integral. -/
theorem rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.conditions
      rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.body rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.result
      rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.integrals := by
  intro env _ t hF
  simp [rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "u" = u at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : (c * (a + b * P.pow x (n))⁻¹)⁻¹ = (a * (c)⁻¹ + b * P.pow x (n) * (c)⁻¹) := by
    rw [mul_inv, inv_inv]; ring
  simp only [hr1] at hF ⊢
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a * c⁻¹ + b * P.pow x n * c⁻¹) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a * c⁻¹ + b * P.pow x n * c⁻¹) ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rfl

theorem rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_real : rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.HoldsForAllExponents .real :=
  rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_off_all_cuts : rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.HoldsOffAllCuts .complex :=
  rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_complex : rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_07Rule012FunctionTimesPowerOfArccothOfOneOverBinomialRewriting_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting.conditions rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting.body rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting.result rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "c" = variableC, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨⟨H6, H7⟩, H8⟩, H9⟩ := hF
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => H7 (by linear_combination h)
  have ha1 : (a * variableC⁻¹ + b * P.pow x n * variableC⁻¹)⁻¹ = variableC * (a + b * P.pow x n)⁻¹ := by field_simp
  simp only [ha1]
  have hn2 : a * variableC⁻¹ + b * P.pow x n * variableC⁻¹ ≠ 0 := by
    rw [show a * variableC⁻¹ + b * P.pow x n * variableC⁻¹ = ((P.pow x n
        * b + a)) / (variableC) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) (H2)
  exact ⟨⟨⟨⟨⟨H2, H6, H2⟩, hn2⟩, H8⟩, H9⟩, trivial⟩

theorem rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_real : rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting.HoldsForAllExponents .real := rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_off_all_cuts : rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting.HoldsOffAllCuts .complex := rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_complex : rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_07Rule011FunctionTimesPowerOfArccothOfBinomialRewriting_holds_off_all_cuts

end

end OSR.Rubi
