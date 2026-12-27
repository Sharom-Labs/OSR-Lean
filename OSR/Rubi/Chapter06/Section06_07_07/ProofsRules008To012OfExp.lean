module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
public import OSR.Toolkit.LinearCombinationFunctions
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi677r8` with the condition `e ≠ 0`. -/
def rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate : CalculusRule :=
  { rubi06_07_07Rule008ExpTimesCoshPowerReduction with
    id := rubi06_07_07Rule008ExpTimesCoshPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.app2 .add (.var "n") (.int 2)) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "n"),
    .ne (.var "n") (.int (-2))] ++ [.ne (.var "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #8: raising `n` by 2. -/
theorem rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate.conditions
      rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate.body
        rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate.result
      rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate, rubi06_07_07Rule008ExpTimesCoshPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨⟨hlf1, hn1⟩, hl1, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d + e * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d + e * x) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sinh _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cosh _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 2) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n *
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 1) = P.pow (I.fn UnaryOperation.cosh (d + e * t)) n *
    (I.fn UnaryOperation.cosh (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * (n + 2) ^ 2 + -(b ^ 2 * c ^ 2 * I.ln (F) ^ 2) = w1 at *
  generalize hw2 : n + 1 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

theorem rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_real : rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_off_all_cuts : rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_complex : rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate.HoldsForAllExponents
  .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi06_07_07Rule008ExpTimesCoshPowerReduction_holds_complex : rubi06_07_07Rule008ExpTimesCoshPowerReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate) rfl []
    (by simp [rubi06_07_07Rule008ExpTimesCoshPowerReduction, rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate]) (by simp)
    rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi06_07_07Rule008ExpTimesCoshPowerReduction_holds_real : rubi06_07_07Rule008ExpTimesCoshPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate) rfl []
    (by simp [rubi06_07_07Rule008ExpTimesCoshPowerReduction, rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate]) (by simp)
    rubi06_07_07Rule008ExpTimesCoshPowerReductionNondegenerate_holds_real.off_all_cuts_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_07Rule011ExpTimesTanhPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule011ExpTimesTanhPowerRewriting.conditions rubi06_07_07Rule011ExpTimesTanhPowerRewriting.body rubi06_07_07Rule011ExpTimesTanhPowerRewriting.result rubi06_07_07Rule011ExpTimesTanhPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule011ExpTimesTanhPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4, H5⟩ := hc
  simp only [L.fn.tanh_eq, L.fn.cosh_exp, L.fn.sinh_exp] at hF ⊢
  obtain ⟨H6, H7, H8⟩ := hF
  have hc_1 := L.fn.tanh_ne _ H7
  rw [L.fn.cosh_exp] at hc_1
  have hx1 : I.exp (d + e * x) ≠ 0 := (L.fn.exp_ne _)
  have hn1 : I.exp (d + e * x) ^ 2 + 1 ≠ 0 := fun h => hc_1 (by
    rw [show (I.exp (d + e * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹ = (I.exp (d + e * x) ^ 2 + 1)
        * (1 / (2 * I.exp (d + e * x))) by (generalize I.exp (d + e * x) = X1 at *; field_simp), h,
        zero_mul])
  have hn2 : I.exp (d + e * x) - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show (I.exp (d + e * x) - (I.exp (d + e * x))⁻¹) * 2⁻¹ * ((I.exp (d + e
        * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹)⁻¹ = (I.exp (d + e * x) - 1) * ((I.exp (d + e
        * x) + 1) / (I.exp (d + e
        * x) ^ 2 + 1)) by (generalize I.exp (d + e * x) = X1 at *; field_simp; ring), h, zero_mul])
  have hn3 : I.exp (d + e * x) + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show (I.exp (d + e * x) - (I.exp (d + e * x))⁻¹) * 2⁻¹ * ((I.exp (d + e
        * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹)⁻¹ = (I.exp (d + e * x) + 1) * ((I.exp (d + e
        * x) - 1) / (I.exp (d + e
        * x) ^ 2 + 1)) by (generalize I.exp (d + e * x) = X1 at *; field_simp; ring), h, zero_mul])
  have hz1 : (I.exp (d + e * x) ^ 2 + 1) ^ (-k1) = ((I.exp (d + e
      * x) ^ 2 + 1) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := (I.exp (d + e * x) - (I.exp (d + e * x))⁻¹) * 2⁻¹ * ((I.exp (d + e
      * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹)⁻¹) (e := (k1 : 𝕜)) (r := (I.exp (d + e * x) - 1) ^ k1
      * (I.exp (d + e * x) + 1) ^ k1 * ((I.exp (d + e
      * x) ^ 2 + 1) ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show (I.exp (d + e * x) - (I.exp (d + e * x))⁻¹) * 2⁻¹ * ((I.exp (d + e
          * x) + (I.exp (d + e * x))⁻¹) * 2⁻¹)⁻¹ = (I.exp (d + e * x) - 1) * (I.exp (d + e
          * x) + 1) * (I.exp (d + e
          * x) ^ 2 + 1) ^ (-1 : ℤ) by (generalize I.exp (d + e * x) = X1 at *; field_simp; ring),
          mul_zpow, mul_zpow, ← zpow_mul (I.exp (d + e * x) ^ 2 + 1),
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have he1 : I.exp (2 * (d + e * x)) = I.exp (d + e * x) ^ 2 := by
    rw [show 2 * (d + e * x) = d + e * x + (d + e * x) by ring, L.fn.exp_add]; ring
  simp only [he1]
  have hn4 : -1 + I.exp (d + e * x) ^ 2 ≠ 0 := by
    rw [show -1 + I.exp (d + e * x) ^ 2 = (I.exp (d + e * x) - 1) * (I.exp (d + e * x) + 1) by ring]
    exact mul_ne_zero (hn2) (hn3)
  have hp2 := L.pow_eq_of_zpow_eq (v := -1 + I.exp (d + e * x) ^ 2) (e := (k1 : 𝕜)) (r := (I.exp (d + e
      * x) - 1) ^ k1 * (I.exp (d + e * x) + 1) ^ k1) k1 (hn4)
      (by ring) (by
      rw [show -1 + I.exp (d + e * x) ^ 2 = (I.exp (d + e * x) - 1) * (I.exp (d + e
          * x) + 1) by ring, mul_zpow])
  have hn5 : 1 + I.exp (d + e * x) ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := 1 + I.exp (d + e * x) ^ 2) (e := (k1 : 𝕜)) (r := (I.exp (d + e
      * x) ^ 2 + 1) ^ k1) k1 (hn5)
      (by ring) (by
      rw [show 1 + I.exp (d + e * x) ^ 2 = (I.exp (d + e * x) ^ 2 + 1) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨⟨H6, hp2.1⟩, hp3.1, (zpow_ne_zero k1 hn1)⟩, ?_⟩
  ring

theorem rubi06_07_07Rule011ExpTimesTanhPowerRewriting_holds_real : rubi06_07_07Rule011ExpTimesTanhPowerRewriting.HoldsForAllExponents .real := rubi06_07_07Rule011ExpTimesTanhPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi06_07_07Rule011ExpTimesTanhPowerRewriting_holds_complex : rubi06_07_07Rule011ExpTimesTanhPowerRewriting.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <| rubi06_07_07Rule011ExpTimesTanhPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi06_07_07Rule012ExpTimesCothPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule012ExpTimesCothPowerRewriting.conditions rubi06_07_07Rule012ExpTimesCothPowerRewriting.body rubi06_07_07Rule012ExpTimesCothPowerRewriting.result rubi06_07_07Rule012ExpTimesCothPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule012ExpTimesCothPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "n" = n at *
  obtain ⟨⟨k, rfl⟩, -⟩ := hc
  obtain ⟨h1, h2, h3⟩ := hF
  have hs := L.fn.coth_ne _ h2
  have h4 := L.pow.ne_zero _ _ h3
  rw [L.fn.coth_eq] at h4
  have hch := left_ne_zero_of_mul h4
  have h5 : I.exp (2 * (d + e * x)) = I.exp (d + e * x) * I.exp (d + e * x) := by
    rw [← L.fn.exp_add]; exact congrArg I.exp (by ring)
  have h6 := L.fn.exp_ne (d + e * x)
  have e1 : 1 + I.exp (2 * (d + e * x)) = 2 * I.exp (d + e * x) * I.fn .cosh (d + e * x) := by
    rw [h5, L.fn.cosh_exp]; field_simp; ring
  have e2 : -1 + I.exp (2 * (d + e * x)) = 2 * I.exp (d + e * x) * I.fn .sinh (d + e * x) := by
    rw [h5, L.fn.sinh_exp]; field_simp; ring
  have h7 := mul_ne_zero (mul_ne_zero two_ne_zero h6) hch
  have h8 := mul_ne_zero (mul_ne_zero two_ne_zero h6) hs
  rw [e1, e2, L.fn.coth_eq]
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h7 rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h8 rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  rw [p1.2, p2.2, p3.2]
  refine ⟨⟨⟨h1, p1.1⟩, p2.1, zpow_ne_zero k h8⟩, ?_⟩
  rw [mul_zpow, mul_zpow _ (I.fn .sinh _), mul_zpow _ (I.fn .sinh _)⁻¹, inv_zpow]
  have h9 := zpow_ne_zero k (mul_ne_zero two_ne_zero h6)
  have h10 := zpow_ne_zero k hs
  generalize (2 * I.exp (d + e * x)) ^ k = W at *
  generalize I.fn .sinh (d + e * x) ^ k = S at *
  generalize I.fn .cosh (d + e * x) ^ k = C at *
  field_simp

theorem rubi06_07_07Rule012ExpTimesCothPowerRewriting_holds_real : rubi06_07_07Rule012ExpTimesCothPowerRewriting.HoldsForAllExponents .real := rubi06_07_07Rule012ExpTimesCothPowerRewriting_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi06_07_07Rule012ExpTimesCothPowerRewriting_holds_complex : rubi06_07_07Rule012ExpTimesCothPowerRewriting.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <| rubi06_07_07Rule012ExpTimesCothPowerRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

end

end OSR.Rubi
