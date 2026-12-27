module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.5 #3: rewriting as the same integral. -/
theorem rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated.conditions
      rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated.body rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated.result
      rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated_holds_real : rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .real :=
  rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated_holds_complex : rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 7.2.5 #9: rewriting as another integral. -/
theorem rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions
      rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.result
      rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, he2, hi1, ho1, hi2, ho2, ho3, hi3, ho4, -, -, -, -⟩ := hcs
  have hv1 : e1 = -(-(c * d1)) := by linear_combination he1
  subst hv1
  clear he1
  have hv2 : e2 = -(c * d2) := by linear_combination he2
  subst hv2
  clear he2
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have ho31n := oc.ne _ _ (oc.trans _ _ _ ho3 ho1)
  have ho32n := oc.ne _ _ (oc.trans _ _ _ ho3 ho2)
  have ho34n := oc.ne _ _ (oc.trans _ _ _ ho3 ho4)
  have ho4n := oc.ne _ _ ho4
  have hbdn := chc.eventually_sqrt_factors_defined_ne_zero ic hbd
  have hbdr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbdn.1.mono fun _ h => h.1
  have hbds5 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbdn.2.mono fun _ h => Or.inl h.1
  have hbdr7 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbdn.1.mono fun _ h => h.2
  have hbds7 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbdn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdr52 := ic.root_sq _ hbdr5.self_of_nhds
  have hbds5u0 := ic.radicand_ne_zero_of_root_ne_zero hbdr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds5.self_of_nhds)
  have hbds50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds5.self_of_nhds
  have hbdr72 := ic.root_sq _ hbdr7.self_of_nhds
  have hbds7u0 := ic.radicand_ne_zero_of_root_ne_zero hbdr7.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds7.self_of_nhds)
  have hbds70 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds7.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbdr5 hbds5 hbdr7 hbds7 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W1 at *
  generalize P.pow (d1 + (-(-(c * d1))) * t) p = W2 at *
  generalize P.pow (d2 + (-(c * d2)) * t) p = W3 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (f + g * t) m = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d1 + (-(-(c * d1))) * t = z2 at *
  generalize hz3 : d2 + (-(c * d2)) * t = z3 at *
  generalize hz5 : a + b * z1 = z5 at *
  field_simp

theorem rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real : rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .real :=
  rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex : rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex StrictOrderLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.body rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.result rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d1" = d1, env "e1" = e1, env "d2" = d2,
      env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Ho1, Hg1, Ho2, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k2 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arccosh (c * x) * b) ^ (k2 + 1) = (a + I.fn .arccosh (c * x) * b) ^ k2
      * (a + I.fn .arccosh (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k2 : 𝕜) + 1) (r := (a + I.fn .arccosh (c * x) * b) ^ k2
      * (a + I.fn .arccosh (c * x) * b)) (k2 + 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, hz1])
  have hz2 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k2 : 𝕜) + 1 + -1) (r := (a + I.fn .arccosh (c * x)
      * b) ^ k2) k2 ((L.pow.ne_zero _ _ H11))
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hp6 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : d2 ≠ 0 := fun h => H4 (by linear_combination -c * h)
  have hn3 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)) (hn2)
  have hn4 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn5 : b * c * I.root (-1 * d1 * d2) 2 * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * ((k2 : 𝕜) + 1) = b * c * I.root (-1 * d1 * d2) 2
        * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne_zero (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho2).2).1) hn3)))
        (hn4)
  have hn6 : -1 + c * x ≠ 0 := neg_one_add_ne_zero_of_arccosh_linear hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.2.1) H6 (by ring)
  refine ⟨⟨hp6.1, H10, hp3.1⟩, ⟨⟨⟨⟨hp1.1, H10, hp3.1⟩, (Eq.mp (congrArg (I.rootDefined · 2)
      (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho2).2).1), hn5⟩, (Eq.mp (congrArg
      (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho2).2).1), hn5⟩,
      ⟨fun _ => FunctionHasDerivativeAt.arccosh hc H10 hn6 rfl, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_eq_mul_roots_of_linear_radicands S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg1 Ho2 (hc.root _ H10).2.1 (hc.root _ H10).1 ((L.root_ne_zero (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1) ((hc.root _ H10).2.2)))
              ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).1) hn6))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arccosh (c * x) * b) ^ k2 * (f + g * x) ^ k1
      * I.root (d2 + (-(c * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2)) / I.root (-1 * d1
      * d2) 2) hq3 ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arccosh (c * x) * b) ^ k2 * (f + g * x) ^ k1
      * I.root (d2 + (-(c * d2)) * x) 2 ^ 2)) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2
      * I.root (-1 + c * x) 2)) hs1 ?_
  have hs2 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arccosh (c * x) * b) ^ k2 * (f + g * x) ^ k1 * d1 * (c
      * x + 1))) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2 * I.root (-1 + c * x) 2)) hs2 ?_
  have hx1 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg1 Ho2).2).1) hn3)
  have hx2 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1)
          ((hc.root _ H10).2.2))
  have hx3 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H10).1) hn6)
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn9 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize (a + X1 * b) ^ k2 = X3 at *
  generalize I.root (d1 + (c * d1) * x) 2 = X4 at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = X5 at *
  generalize I.root (-1 + c * x) 2 = X6 at *
  generalize I.root (1 + c * x) 2 = X7 at *
  generalize I.root (-1 * d1 * d2) 2 = X8 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k2 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_real : rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .real := rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_complex : rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

end

end OSR.Rubi
