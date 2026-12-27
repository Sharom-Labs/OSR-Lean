module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules001To019
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter03.Section03_02_02.ProofsRule001WithLinearPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_02.ProofsRule002WithLinearPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_02.ProofsRule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_02.ProofsRule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_02.ProofsRules009To015OfTwoLinearPowers -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_02.ProofsRules018To019OfQuadraticPowerByRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter03.Section03_02_02.ProofsMobiusSubstitutionOrders
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.2: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting.conditions rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting.body rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting.result rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "h" = h₀, env "m" = m, env "A" = A, env "B" = B,
      env "e" = e, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  have hn1 : b * d ≠ 0 := by
    rw [show b * d = b * d by ring]
    exact mul_ne_zero (H6) (H7)
  obtain rfl : f = a * c * h₀ / (b * d) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hn2 : b * d ≠ 0 := by
    rw [show b * d = b * d by ring]
    exact mul_ne_zero (H6) (H7)
  obtain rfl : g = h₀ * (a * d + b * c) / (b * d) := (eq_div_iff (hn2)).2
      (by linear_combination hq2)
  have hv1 : c + d * x ≠ 0 := hF.2.1.1.1
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hn3 : a + b * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by
    rw [show (a + b * x) * (c + d * x)⁻¹ = (a + b * x) * (1 / (c + d * x)) by
        field_simp, h, zero_mul])
  have hz1 : b ^ (-k1) = (b ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H6 (-1) 0 (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H7 (-1) 0 (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := a * c * h₀ / (b * d) + h₀ * (a * d + b * c) /
      (b * d) * x + h₀ * x ^ 2) (e := (k1 : 𝕜)) (r := h₀ ^ k1 * (a + b * x) ^ k1 *
      (c + d * x) ^ k1 * (b ^ k1)⁻¹ * (d ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a * c * h₀ / (b * d) + h₀ * (a * d + b * c) / (b * d) * x + h₀ * x ^ 2 = h₀ *
          (a + b * x) * (c + d * x) * b ^ (-1 : ℤ) * d ^ (-1 : ℤ) by
          (field_simp <;> ring), mul_zpow, mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b,
            ← zpow_mul d, show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2])
  have hp2 := L.pow_eq_of_zpow_eq (v := h₀) (e := (k1 : 𝕜)) (r := h₀ ^ k1) k1 (H2)
      (by ring) (rfl)
  have hp3 := L.pow_eq_of_zpow_eq (v := b) (e := (k1 : 𝕜)) (r := b ^ k1) k1 (H6)
      (by ring) (rfl)
  have hp4 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H7)
      (by ring) (rfl)
  have hn4 : a + b * x ≠ 0 := fun h => hn3 (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (k1 : 𝕜)) (r := (a + b * x) ^ k1) k1 (hn4)
      (by ring) (rfl)
  have hp6 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d * x) ^ k1) k1 (hv1)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  refine ⟨⟨⟨hp5.1, hp6.1⟩, ⟨⟨hv1, H12⟩, H13⟩, H14⟩, ⟨hp2.1, ⟨hp3.1, hp4.1⟩, mul_ne_zero
      ((zpow_ne_zero k1 H6)) ((zpow_ne_zero k1 H7))⟩, ?_⟩
  ring

theorem rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting_holds_real : rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting.HoldsForAllExponents .real := rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting_holds_complex : rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule018QuadraticPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.conditions rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.body rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.result rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsEmpty.forall_iff,
      IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "h" = h₀, env "m" = m, env "A" = A, env "B" = B,
      env "e" = e, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "d" = d, env "mn" = mn,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, hq2, hq3, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : mn = -(k1 : 𝕜) := by linear_combination hq1
  have hn1 : b * d ≠ 0 := by
    rw [show b * d = b * d by ring]
    exact mul_ne_zero (H6) (H7)
  obtain rfl : f = a * c * h₀ / (b * d) := (eq_div_iff (hn1)).2 (by linear_combination hq2)
  have hn2 : b * d ≠ 0 := by
    rw [show b * d = b * d by ring]
    exact mul_ne_zero (H6) (H7)
  obtain rfl : g = h₀ * (a * d + b * c) / (b * d) := (eq_div_iff (hn2)).2
      (by linear_combination hq3)
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hz1 : b ^ (-k2) = (b ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H6 (-1) 0 (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : d ^ (-k2) = (d ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H7 (-1) 0 (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := a * c * h₀ / (b * d) + h₀ * (a * d + b * c) /
      (b * d) * x + h₀ * x ^ 2) (e := (k2 : 𝕜)) (r := h₀ ^ k2 * (a + b * x) ^ k2 *
      (c + d * x) ^ k2 * (b ^ k2)⁻¹ * (d ^ k2)⁻¹) k2 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a * c * h₀ / (b * d) + h₀ * (a * d + b * c) / (b * d) * x + h₀ * x ^ 2 = h₀ *
          (a + b * x) * (c + d * x) * b ^ (-1 : ℤ) * d ^ (-1 : ℤ) by
          (field_simp <;> ring), mul_zpow, mul_zpow, mul_zpow, mul_zpow, ← zpow_mul b,
            ← zpow_mul d, show (-1 : ℤ) * k2 = -k2 by ring, hz1, hz2])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (k1 : 𝕜)) (r := (a + b * x) ^ k1) k1
      (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz3 : (c + d * x) ^ (-k1) = ((c + d * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow.ne_zero _ _ H12) (-1) 0 (by ring) (by
      simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -(k1 : 𝕜)) (r := ((c + d * x) ^ k1)⁻¹) (-k1)
      (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz3)
  have hp4 := L.pow_eq_of_zpow_eq (v := h₀) (e := (k2 : 𝕜)) (r := h₀ ^ k2) k2 (H2)
      (by ring) (rfl)
  have hp5 := L.pow_eq_of_zpow_eq (v := b) (e := (k2 : 𝕜)) (r := b ^ k2) k2 (H6)
      (by ring) (rfl)
  have hp6 := L.pow_eq_of_zpow_eq (v := d) (e := (k2 : 𝕜)) (r := d ^ k2) k2 (H7)
      (by ring) (rfl)
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (k2 : 𝕜)) (r := (a + b * x) ^ k2) k2
      ((L.pow.ne_zero _ _ H11))
      (by ring) (rfl)
  have hp8 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d * x) ^ k2) k2
      ((L.pow.ne_zero _ _ H12))
      (by ring) (rfl)
  have hp9 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d * x) ^ k1) k1
      ((L.pow.ne_zero _ _ H12))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2] at H13 H14 ⊢
  refine ⟨⟨⟨hp7.1, hp8.1⟩, ⟨⟨hp2.1, hp9.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H12))⟩, H13⟩, H14⟩,
      ⟨hp4.1, ⟨hp5.1, hp6.1⟩, mul_ne_zero ((zpow_ne_zero k2 H6)) ((zpow_ne_zero k2 H7))⟩, ?_⟩
  ring

theorem rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_real : rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_complex : rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule019QuadraticPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.x rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.body rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.result rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.integrals
        rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.substs := by
  intro env hc
  apply rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_of_laws L env
  intro c h
  simp only [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := hc _ (List.getElem_mem (l := rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 0) (by decide))
    simpa [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, mul_assoc] using h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 1) (by decide))
    simpa [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, mul_assoc] using h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 2) (by decide))
    simpa [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, mul_assoc] using h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 3) (by decide))
    exact h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 4) (by decide))
    exact h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 11) (by decide))
    exact h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 12) (by decide))
    exact h

theorem rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real : rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .real := rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex : rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.x rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.body rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.result rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.integrals
        rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.substs := by
  intro env hc
  apply rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_of_laws L env
  intro c h
  simp only [rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · have h := hc _ (List.getElem_mem (l := rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 0) (by decide))
    simpa [rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, mul_assoc] using h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 1) (by decide))
    exact h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 2) (by decide))
    exact h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 5) (by decide))
    simpa [rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, mul_assoc] using h
  · have h := hc _ (List.getElem_mem (l := rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions) (n := 13) (by decide))
    exact h

theorem rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real : rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .real := rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex : rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
