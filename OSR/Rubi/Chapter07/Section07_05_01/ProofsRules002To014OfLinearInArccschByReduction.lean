module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules001To036
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReciprocalSubstitution
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.5.1 #2: rewriting as another integral. -/
theorem rubi07_05_01Rule002ArccschReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_01Rule002ArccschReduction.conditions
      rubi07_05_01Rule002ArccschReduction.body rubi07_05_01Rule002ArccschReduction.result
      rubi07_05_01Rule002ArccschReduction.integrals := by
  intro env _ t hF
  simp [rubi07_05_01Rule002ArccschReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "c" = c at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c ^ 2 * x ^ 2)⁻¹) hbb (fun x => by ring)
  have hbbr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c ^ 2 * x ^ 2)⁻¹) 2 := hbbn.1
  have hbbs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbbr42 := ic.root_sq _ hbbr4.self_of_nhds
  have hbbs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4.self_of_nhds)
  have hbbs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4.self_of_nhds
  have hg1 : ¬c = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ P.powDefined (c ^ 2 * x ^ 2) (-1) := by
    filter_upwards [hba, hbb, hbbr4, hbbs4] with x hba hbb hbbr4 hbbs4
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬x = 0 ∧ ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (x * I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) := by
    filter_upwards [hba, hbb, hbbr4, hbbs4] with x hba hbb hbbr4 hbbs4
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbbs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹)
    (ic.hasDerivAt_arcsinh (r := 1 + (c ^ 2 * t ^ 2)⁻¹) hbb.self_of_nhds (by ring))
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind)))).fun_add (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbbr4 hbbs4 h1
  generalize I.root (1 + (c ^ 2 * t ^ 2)⁻¹) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh ((c * t)⁻¹) = z2 at *
  field_simp
  grind

theorem rubi07_05_01Rule002ArccschReduction_holds_real : rubi07_05_01Rule002ArccschReduction.HoldsForAllExponents .real :=
  rubi07_05_01Rule002ArccschReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_05_01Rule002ArccschReduction_holds_complex : rubi07_05_01Rule002ArccschReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_01Rule002ArccschReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.5.1 #8: lowering `m` by 1. -/
theorem rubi07_05_01Rule008XPowerTimesLinearInArccschReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_01Rule008XPowerTimesLinearInArccschReduction.conditions
      rubi07_05_01Rule008XPowerTimesLinearInArccschReduction.body rubi07_05_01Rule008XPowerTimesLinearInArccschReduction.result
      rubi07_05_01Rule008XPowerTimesLinearInArccschReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_05_01Rule008XPowerTimesLinearInArccschReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hn1 := hcs
  have hbcn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c ^ 2 * x ^ 2)⁻¹) hbc (fun x => by ring)
  have hbcr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c ^ 2 * x ^ 2)⁻¹) 2 := hbcn.1
  have hbcs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbcr52 := ic.root_sq _ hbcr5.self_of_nhds
  have hbcs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs5.self_of_nhds)
  have hbcs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬c = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬c ^ 2 = 0 ∧ ¬x ^ 2 = 0 ∨ P.powDefined (c ^ 2 * x ^ 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbcr5, hbcs5] with x hba hbb hbc hbcr5 hbcs5
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbcs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c ^ 2 * x ^ 2)⁻¹) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbcr5, hbcs5] with x hba hbb hbc hbcr5 hbcs5
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbcs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹)
    (ic.hasDerivAt_arcsinh (r := 1 + (c ^ 2 * t ^ 2)⁻¹) hbc.self_of_nhds (by ring))
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbcr5 hbcs5 hd1 hd2 h1 hp1 hp2
  generalize I.root (1 + (c ^ 2 * t ^ 2)⁻¹) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh ((c * t)⁻¹) = z2 at *
  generalize P.pow (d * t) (m + (-1)) = W1 at *
  generalize P.pow (d * t) (m + 1) = W2 at *
  generalize P.pow (d * t) m = W3 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi07_05_01Rule008XPowerTimesLinearInArccschReduction_holds_real : rubi07_05_01Rule008XPowerTimesLinearInArccschReduction.HoldsForAllExponents .real :=
  rubi07_05_01Rule008XPowerTimesLinearInArccschReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_05_01Rule008XPowerTimesLinearInArccschReduction_holds_complex : rubi07_05_01Rule008XPowerTimesLinearInArccschReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_01Rule008XPowerTimesLinearInArccschReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi07_05_01Rule005LinearInArcsechOverXSubstitution_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi07_05_01Rule005LinearInArcsechOverXSubstitution.x rubi07_05_01Rule005LinearInArcsechOverXSubstitution.conditions rubi07_05_01Rule005LinearInArcsechOverXSubstitution.body rubi07_05_01Rule005LinearInArcsechOverXSubstitution.result
      rubi07_05_01Rule005LinearInArcsechOverXSubstitution.integrals rubi07_05_01Rule005LinearInArcsechOverXSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_inv_variable_occurs (by decide) hd; ⟨hv, .mul_left (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.inv_mul_variable_of_reciprocal_substitution K)))) (.inv_variable_of_reciprocal_substitution K hv)⟩

theorem rubi07_05_01Rule005LinearInArcsechOverXSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_05_01Rule005LinearInArcsechOverXSubstitution .real :=
  rubi07_05_01Rule005LinearInArcsechOverXSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi07_05_01Rule005LinearInArcsechOverXSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_05_01Rule005LinearInArcsechOverXSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_01Rule005LinearInArcsechOverXSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

theorem rubi07_05_01Rule006LinearInArccschOverXSubstitution_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi07_05_01Rule006LinearInArccschOverXSubstitution.x rubi07_05_01Rule006LinearInArccschOverXSubstitution.conditions rubi07_05_01Rule006LinearInArccschOverXSubstitution.body rubi07_05_01Rule006LinearInArccschOverXSubstitution.result
      rubi07_05_01Rule006LinearInArccschOverXSubstitution.integrals rubi07_05_01Rule006LinearInArccschOverXSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_inv_variable_occurs (by decide) hd; ⟨hv, .mul_left (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.app1 _ (.inv_mul_variable_of_reciprocal_substitution K)))) (.inv_variable_of_reciprocal_substitution K hv)⟩

theorem rubi07_05_01Rule006LinearInArccschOverXSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_05_01Rule006LinearInArccschOverXSubstitution .real :=
  rubi07_05_01Rule006LinearInArccschOverXSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi07_05_01Rule006LinearInArccschOverXSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_05_01Rule006LinearInArccschOverXSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_01Rule006LinearInArccschOverXSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction.conditions rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction.body rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction.result rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  simp only [show (1 + 1 * (c ^ 2 * x ^ 2)⁻¹ : 𝕜) = 1 + (c * x)⁻¹ ^ 2 from by ring]
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : (c * x) ^ 2 + 1 ≠ 0 := sq_add_one_ne_zero_of_eq_inv (fun h => H7 (by linear_combination h))
      (ic.arcsinh_root _ H8).2 (by ring)
  have hn2 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn4 : x ≠ 0 := fun h => H7 (by linear_combination c * h)
  have hn5 : 1 + (c * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + (c * x)⁻¹ ^ 2 = ((c ^ 2 * x ^ 2 + 1)) / (c ^ 2 * x ^ 2) by (field_simp)]
    exact div_ne_zero (hn3) (mul_ne_zero (pow_ne_zero _ H5) (pow_ne_zero _ hn4))
  have hn6 : x ^ 2 * I.root (1 + (c * x)⁻¹ ^ 2) 2 ≠ 0 := by
    rw [show x ^ 2 * I.root (1 + (c * x)⁻¹ ^ 2) 2 = I.root (1 + (c * x)⁻¹ ^ 2) 2 * x ^ 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
        (ic.arcsinh_root _ H8).1) hn5)) (pow_ne_zero _ hn4)
  have hn7 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn8 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn7)
  have hn9 : c * e * (m + 1) ≠ 0 := by
    rw [show c * e * (m + 1) = c * e * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H5) (H2)) (hn7)
  refine ⟨⟨hp1.1, ⟨(by rw [← mul_pow]; exact pow_ne_zero 2 H7),
      (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H8).1)⟩, hn6⟩, ⟨⟨⟨⟨hp1.1,
      H7, H8⟩, hn8⟩, hn9⟩, fun _ => FunctionHasDerivativeAt.arcsinh ic H8 rfl⟩, ?_⟩
  have hx1 : I.root (1 + (c
      * x)⁻¹ ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H8).1) hn5)
  have hn10 : m + 1 ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize I.fn .arcsinh (c * x)⁻¹ = X2 at *
  generalize I.root (1 + (c * x)⁻¹ ^ 2) 2 = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction_holds_real : rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction.HoldsForAllExponents .real := rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction_holds_complex : rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_05_01Rule014LinearPowerTimesLinearInArccschReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi
