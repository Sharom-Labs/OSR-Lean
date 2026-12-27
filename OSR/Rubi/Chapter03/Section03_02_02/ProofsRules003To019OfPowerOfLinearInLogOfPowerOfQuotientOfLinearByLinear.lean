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
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hq₂ := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hm := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hn := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 4) rfl))
  have hb := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 11) rfl))
  have hd := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 12) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0 hq hq₂ hm hn hb hd
  obtain ⟨k, hm⟩ := hm
  obtain ⟨j, hn⟩ := hn
  have i1 : (k : 𝕂) + j + 1 = ((k + j + 1 : ℤ) : 𝕂) := by push_cast; rfl
  have i2 : (k : 𝕂) + j + 2 = ((k + j + 2 : ℤ) : 𝕂) := by push_cast; rfl
  refine ⟨fun _ => ((env "b") * (env "c") + -((env "a") * (env "d"))) ^ (k + j + 1) * ((env "g") *
      ((env "b"))⁻¹) ^ k * ((env "i") * ((env "d"))⁻¹) ^ j, fun v => ((env "a") + (env "b") * v) *
      ((env "c") + (env "d") * v)⁻¹, fun v hF => ?_⟩
  simp only [rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  rw [hm, hn] at hF ⊢
  obtain ⟨⟨k₁, k₅⟩, ⟨⟨hu, k₂⟩, k₃⟩, k₄⟩ := hF
  have hf : (env "f") + (env "g") * v = (env "g") * ((env "b"))⁻¹ * ((env "a") + (env "b") * v) :=
      by field_simp; linear_combination hq
  have h1 := L.pow.ne_zero _ _ k₁
  rw [hf] at h1
  have hW := right_ne_zero_of_mul h1
  have hg := left_ne_zero_of_mul h1
  have hh : (env "h") + (env "i") * v = (env "i") * ((env "d"))⁻¹ * ((env "c") + (env "d") * v) :=
      by field_simp; linear_combination hq₂
  have hi := left_ne_zero_of_mul (hh ▸ L.pow.ne_zero _ _ k₅)
  have hy : (env "b") + -((env "d") * (((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹)) = ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ := by field_simp; ring
  have hy0 : ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hu)
  have hder : HasStrictDerivAt (fun v => ((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹) (((env "b") * (env "c") + -((env "a") * (env "d"))) * (((env "c") +
      (env "d") * v) ^ 2)⁻¹) v := by
    refine ((hasStrictDerivAt_affine _ _ v).fun_mul
      (show HasStrictDerivAt (fun v => ((env "c") + (env "d") * v)⁻¹) (-(((env "c") +
          (env "d") * v) ^ 2)⁻¹ * (env "d")) v from
        (hasStrictDerivAt_inv hu).comp v (hasStrictDerivAt_affine _ _ v))).congr_deriv ?_
    field_simp; ring
  rw [hy]
  simp only [i2, L.pow.pow_int]
  refine ⟨hasDerivAt_const _ _, hu, fun E hE _ => ?_, ⟨⟨L.pow.int_defined _ _ (mul_ne_zero hW
      (inv_ne_zero hu)), ⟨k₂, k₃⟩, k₄⟩, L.pow.int_defined _ _ hy0, zpow_ne_zero _ hy0⟩, _,
    hder, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hu)), ?_⟩
  · simp only [hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "c" (by decide)
      (by decide), hE "d" (by decide) (by decide), hE "g" (by decide) (by decide), hE "i"
      (by decide) (by decide), hE "m" (by decide) (by decide), hE "q" (by decide) (by decide), hm,
      hn, i1, L.pow.pow_int, and_true]
    exact ⟨⟨L.pow.int_defined _ _ h0, hb, L.pow.int_defined _ _ hg⟩, hd, L.pow.int_defined _ _ hi⟩
  · generalize P.pow ((env "A") + (env "B") * I.ln ((env "e") * P.pow (((env "a") +
      (env "b") * v) * ((env "c") + (env "d") * v)⁻¹) (env "n"))) (env "p") = T
    rw [hf, hh]
    generalize ((env "b") * (env "c") + -((env "a") * (env "d"))) = D' at h0 ⊢
    generalize ((env "c") + (env "d") * v) = U' at hu ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hu, zpow_ofNat]
    field_simp

theorem rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real : rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .real := rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex : rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule003TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.x rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.body rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.result rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.integrals
        rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hm := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hn := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 5) rfl))
  have hd := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 13) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0 hm hn hq hd
  obtain ⟨k, hm⟩ := hm
  obtain ⟨j, hn⟩ := hn
  have i1 : (j : 𝕂) + 1 = ((j + 1 : ℤ) : 𝕂) := by push_cast; rfl
  have i2 : (k : 𝕂) + j + 2 = ((k + j + 2 : ℤ) : 𝕂) := by push_cast; rfl
  refine ⟨fun _ => ((env "b") * (env "c") + -((env "a") * (env "d"))) ^ (j + 1) * ((env "i") *
      ((env "d"))⁻¹) ^ j, fun v => ((env "a") + (env "b") * v) * ((env "c") + (env "d") * v)⁻¹,
      fun v hF => ?_⟩
  simp only [rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  rw [hm, hn] at hF ⊢
  obtain ⟨⟨k₁, k₅⟩, ⟨⟨hu, k₂⟩, k₃⟩, k₄⟩ := hF
  have hh : (env "h") + (env "i") * v = (env "i") * ((env "d"))⁻¹ * ((env "c") + (env "d") * v) :=
      by field_simp; linear_combination hq
  have hi := left_ne_zero_of_mul (hh ▸ L.pow.ne_zero _ _ k₅)
  have h1 := L.pow.ne_zero _ _ k₁
  have hM : (env "b") * (env "f") + -((env "a") * (env "g")) + ((env "c") *
      (env "g") + -((env "d") * (env "f"))) * (((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹) = ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "f") +
      (env "g") * v) * ((env "c") + (env "d") * v)⁻¹ := by field_simp; ring
  rw [hM]
  have hy : (env "b") + -((env "d") * (((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹)) = ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ := by field_simp; ring
  have hy0 : ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hu)
  have hder : HasStrictDerivAt (fun v => ((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹) (((env "b") * (env "c") + -((env "a") * (env "d"))) * (((env "c") +
      (env "d") * v) ^ 2)⁻¹) v := by
    refine ((hasStrictDerivAt_affine _ _ v).fun_mul
      (show HasStrictDerivAt (fun v => ((env "c") + (env "d") * v)⁻¹) (-(((env "c") +
          (env "d") * v) ^ 2)⁻¹ * (env "d")) v from
        (hasStrictDerivAt_inv hu).comp v (hasStrictDerivAt_affine _ _ v))).congr_deriv ?_
    field_simp; ring
  rw [hy]
  simp only [i2, L.pow.pow_int]
  refine ⟨hasDerivAt_const _ _, hu, fun E hE _ => ?_, ⟨⟨L.pow.int_defined _ _ (mul_ne_zero
      (mul_ne_zero h0 h1) (inv_ne_zero hu)), ⟨k₂, k₃⟩, k₄⟩, L.pow.int_defined _ _ hy0,
      zpow_ne_zero _ hy0⟩, _,
    hder, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hu)), ?_⟩
  · simp only [hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "c" (by decide)
      (by decide), hE "d" (by decide) (by decide), hE "i" (by decide) (by decide), hE "q"
      (by decide) (by decide), hn, i1, L.pow.pow_int, and_true]
    exact ⟨L.pow.int_defined _ _ h0, hd, L.pow.int_defined _ _ hi⟩
  · generalize P.pow ((env "A") + (env "B") * I.ln ((env "e") * P.pow (((env "a") +
      (env "b") * v) * ((env "c") + (env "d") * v)⁻¹) (env "n"))) (env "p") = T
    rw [hh]
    generalize ((env "b") * (env "c") + -((env "a") * (env "d"))) = D' at h0 ⊢
    generalize ((env "c") + (env "d") * v) = U' at hu ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hu, zpow_ofNat]
    field_simp

theorem rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_real : rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .real := rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_complex : rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule008TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
