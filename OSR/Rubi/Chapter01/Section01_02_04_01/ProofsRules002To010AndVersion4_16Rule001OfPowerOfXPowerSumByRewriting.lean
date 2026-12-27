module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_01.StatedRules002To010AndVersion4_16Rule001
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.conditions rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.body rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.result rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.integrals := by
  intro env hc t hF
  have hq : env "q" = env "n" := by
    have h := (hc (.eq (.var "n") (.var "q")) (by simp [rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting])).2.2
    simp only [eval] at h
    exact h.symm
  have hr : env "r" = env "n" := by
    have h := (hc (.eq (.var "r") (.var "n")) (by simp [rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting])).2.2
    simpa only [eval] using h
  have hsum : ∀ w : 𝕜, ∀ k : ℤ, env "a" * w ^ k + env "b" * w ^ k + env "c" * w ^ k =
      (env "a" + env "b" + env "c") * w ^ k := fun w k => by ring
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting, Defined, eval, hq, hr, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting, Defined, eval, hq, hr, hkp] at h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting, Defined, eval, hq, hr, hkn, hkp, hsum] at hw ⊢
    exact hw
  · exact Eventually.of_forall fun _ => by simp [rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting, Defined]
  · simp only [rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.integrals.map (·.1)) Φ "x" w)
        rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.result) = Φ "I1" := by
      funext w
      simp [rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting, eval, hq, hr, hkn, hkp, hsum]

theorem rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting_holds_real_integer_exponents : rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.Holds .real := rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting_holds_complex_integer_exponents : rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.Holds .complex := rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution.x rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution.conditions rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution.body rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution.result
      rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution.integrals rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "u0" "u1" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .pow (.app2 _ (.app2 _ (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by
    decide))) (.app2 _ (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide)))) (.app2 _ (.var rfl)
    (.pow .of_linear_substitution (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp
    [DefinedWithPowers]) (by simp [evalWithPowers, show rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution.x = "x" from rfl])) (by decide)))) (.var rfl) (by
    decide)

theorem rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution .real :=
  rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_04_01Rule010PowerOfPowerSumInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_04_01Rule002PowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_01Rule002PowerOfXPowerSumRewriting.conditions rubi01_02_04_01Rule002PowerOfXPowerSumRewriting.body rubi01_02_04_01Rule002PowerOfXPowerSumRewriting.result rubi01_02_04_01Rule002PowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_01Rule002PowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r,
      env "p" = p at *
  obtain ⟨rfl, -, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) * q) (r := P.pow x q ^ k1) k1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H9 H8
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := 2 * (n + -1 * q)) (r := P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹) 1 (-1) 0 H10 H8
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
      * a ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) (e := (k1 : 𝕜)) (r := (P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
      * a) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1 * q) = (P.pow x (2
          * n + -1 * q) * c + P.pow x n * b + P.pow x q * a) by ring, ])
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H8)
  have hn2 : a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
        * (P.pow x q)⁻¹) = ((P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q
        * a)) / (P.pow x q) by (generalize P.pow x (2 * n + -1 * q) = X3 at *; generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn1) ((L.pow_ne H8))
  have hz1 : P.pow x q ^ (-k1) = (P.pow x q ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H8) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
      * (P.pow x q)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x (2 * n + -1 * q) * c + P.pow x n
      * b + P.pow x q * a) ^ k1 * (P.pow x q ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x n * (P.pow x q)⁻¹) + c * (P.pow x (2 * n + -1 * q)
          * (P.pow x q)⁻¹) = (P.pow x (2 * n + -1 * q) * c + P.pow x n * b + P.pow x q * a)
          * P.pow x q ^ (-1 : ℤ) by (generalize P.pow x (2 * n + -1 * q) = X3 at *; generalize P.pow x n = X2 at *; generalize P.pow x q = X1 at *; field_simp; ring), mul_zpow, ← zpow_mul (P.pow x q), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨hp1.1, ⟨hp2.1, hp3.1⟩, hp5.1⟩, ?_⟩
  have hx2 : P.pow x q ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H8))
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow x (2 * n + -1 * q) = X3 at *
  generalize X1 ^ k1 = X4 at *
  generalize (X3 * c + X2 * b + X1 * a) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_04_01Rule002PowerOfXPowerSumRewriting_holds_real : rubi01_02_04_01Rule002PowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_02_04_01Rule002PowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_01Rule002PowerOfXPowerSumRewriting_holds_complex : rubi01_02_04_01Rule002PowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_01Rule002PowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_04_01Rule009PowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_01Rule009PowerOfXPowerSumRewriting.conditions rubi01_02_04_01Rule009PowerOfXPowerSumRewriting.body rubi01_02_04_01Rule009PowerOfXPowerSumRewriting.result rubi01_02_04_01Rule009PowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_01Rule009PowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r,
      env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11⟩ := hF
  exact ⟨⟨⟨⟨H8, H9⟩, H10⟩, H11⟩, rfl⟩

theorem rubi01_02_04_01Rule009PowerOfXPowerSumRewriting_holds_real : rubi01_02_04_01Rule009PowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_02_04_01Rule009PowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_01Rule009PowerOfXPowerSumRewriting_holds_complex : rubi01_02_04_01Rule009PowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_01Rule009PowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_04_01Rule006PowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_01Rule006PowerOfXPowerSumReduction.conditions rubi01_02_04_01Rule006PowerOfXPowerSumReduction.body rubi01_02_04_01Rule006PowerOfXPowerSumReduction.result rubi01_02_04_01Rule006PowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_01Rule006PowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_01Rule006PowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r,
      env "p" = p at *
  obtain ⟨rfl, -, Ho1, H1, Hg1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := q + -1) (r := P.pow x q * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := 2 * n + -1 * q + -1) (r := P.pow x (2 * n + -1 * q)
      * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := n + -1 * q) (r := P.pow x n * (P.pow x q)⁻¹) 1 (-1) 0 H10 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) (e := p + -1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) p * (a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1 * q))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q)) (e := p + -1 * 1) (r := P.pow (a * P.pow x q + b * P.pow x n + c * P.pow x (2
      * n + -1 * q)) p * (a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q))⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨⟨H9, hp4.1⟩, ⟨⟨H9, H10⟩, H11⟩, hp6.1⟩, ⟨⟨⟨⟨⟨H9, H10⟩, H11⟩, H12⟩, H2⟩, H2⟩, ?_⟩
  have hx1 : P.pow x q ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a * P.pow x q + b * P.pow x n + c * P.pow x (2 * n + -1
      * q) ≠ 0 := (L.pow.ne_zero _ _ H12)
  generalize P.pow x q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow x (2 * n + -1 * q) = X3 at *
  generalize P.pow (a * X1 + b * X2 + c * X3) p = X4 at *
  generalize eD1 : a * X1 + b * X2 + c * X3 = D1 at *
  generalize eD2 : p * (2 * n + -1 * q) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_04_01Rule006PowerOfXPowerSumReduction_holds_real : rubi01_02_04_01Rule006PowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_04_01Rule006PowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_01Rule006PowerOfXPowerSumReduction_holds_complex : rubi01_02_04_01Rule006PowerOfXPowerSumReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_01Rule006PowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
