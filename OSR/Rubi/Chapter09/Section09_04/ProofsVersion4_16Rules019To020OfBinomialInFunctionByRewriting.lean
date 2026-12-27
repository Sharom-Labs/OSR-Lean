module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_04.StatedVersion4_16Rules019To020
import Mathlib.RingTheory.RootsOfUnity.Complex
import OSR.Toolkit.BinomialFractionSums
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.LinearCombinationSums
import OSR.Toolkit.RootOfUnitySums
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.4: `∫ 1/(a + b v^n) dx` as a sum over the roots of unity -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

theorem rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting.heads rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting.heads, imaginaryUnit, finiteSum], fun E hE => by
    have L := InterpretationLaws.complexWithHeads E
    have hS := hE finiteSum (by simp [rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting.heads]) _ rfl
    obtain ⟨i1, i2⟩ := imaginaryUnit_complex (by simp [rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting.heads]) hE
    refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
    simp only [rubi09_04Version4_16Rule019OneOverBinomialInFunctionRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
    read_rule
    have h2 : (FieldInterpretation.complex.withHeadInterpretation E).toInt? 2 = some 2 := toInt_nat _ 2 (by norm_num)
    simp only [toInt?_neg_one, h2, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
      IsEmpty.forall_iff, true_and, and_true, zpow_neg, true_or, zpow_ofNat, pow_one, L.pow.pow_neg_one] at hc hF ⊢
    obtain ⟨⟨m, hm⟩, n0, ⟨r1, pr⟩, b0, hr⟩ := hc
    obtain ⟨⟨v1, pv⟩, hu⟩ := hF
    obtain ⟨K, K0, hK⟩ := (PolynomialLawsNearPoint.complexWithHeads E).exists_pos_nat_eq_of_int_pos (2 * m) (by push_cast; linear_combination 2 * hm) n0
    have hKm : (K : ℤ) = 2 * m := by exact_mod_cast (by linear_combination 2 * hm - hK : (K : ℂ) = 2 * m)
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
    have N0 : N ≠ 0 := by omega
    have hN : env "n" * 2⁻¹ = N := by exact_mod_cast hm
    have hn : env "n" = 2 * N := by linear_combination 2 * hN
    have NC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N0
    have r0 := L.pow.ne_zero _ _ pr
    have a0 : env "a" ≠ 0 := fun h => L.alg.ne_zero _ _ pr (by rw [hr, h, mul_zero, zero_mul])
    have hv : (PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x]) (env "n") = ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x] ^ 2) ^ N := by
      rw [hn]; exact by
        have := L.pow.pow_int ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x]) (2 * N : ℤ)
        push_cast at this
        rw [this, zpow_mul]; norm_cast
    have hr' : ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "r" [env "a", env "b", env "n"]) ^ N = -1 * env "a" * (env "b")⁻¹ := by
      rw [← hr, hN]; exact_mod_cast (L.pow.pow_int _ (N : ℤ)).symm
    rw [hv] at hu ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "r" [env "a", env "b", env "n"] = r at *
    have hy : ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x] ^ 2 * r⁻¹) ^ N ≠ 1 := fun h => hu (by
      rw [mul_pow, inv_pow, hr'] at h
      field_simp at h
      linear_combination -h)
    obtain ⟨s1, s2⟩ := sum_inv_one_sub_mul_inv_primitive_root_pow N0 (Complex.isPrimitiveRoot_exp N N0) hy
    have e : ∀ k : ℕ, (FieldInterpretation.complex.withHeadInterpretation E).exp ((FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] *
        (FieldInterpretation.complex.withHeadInterpretation E).pi * (4 * ((k : ℂ) + 1) * (env "n")⁻¹)) =
        Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1) := fun k => by
      change Complex.exp (E.head _ _ * Real.pi * _) = _
      rw [i1]
      exact exp_I_mul_pi_mul_eq_exp_pow (k + 1) (by rw [hn]; push_cast; field_simp; try ring)
    have n1 : env "n" ≠ 0 := by simpa [hn] using NC
    have z0 : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I / N) ^ k ≠ 0 := fun k => pow_ne_zero _ (Complex.exp_ne_zero _)
    refine (fun fs => ⟨fs.1, by simpa using ⟨a0, n1⟩, (congrArg (fun S => 2 * (env "a" * env "n")⁻¹ * S) fs.2).trans ?_⟩)
      (finiteSum_from_one_eq_sum_range hS N hN (g := ⟨fun k => 1 * (1 + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x] ^ 2 * ((FieldInterpretation.complex.withHeadInterpretation E).exp
        ((FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] * (FieldInterpretation.complex.withHeadInterpretation E).pi *
          (4 * k * (env "n")⁻¹)) * r)⁻¹)⁻¹, fun k =>
        ((FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "v" [x] ∧ (((FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] ∧ ¬env "n" = 0) ∧
          (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "r" [env "a", env "b", env "n"]) ∧ ¬(FieldInterpretation.complex.withHeadInterpretation E).exp ((FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] * (FieldInterpretation.complex.withHeadInterpretation E).pi *
          (4 * k * (env "n")⁻¹)) * r = 0) ∧
        ¬1 + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x] ^ 2 * ((FieldInterpretation.complex.withHeadInterpretation E).exp ((FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] * (FieldInterpretation.complex.withHeadInterpretation E).pi *
          (4 * k * (env "n")⁻¹)) * r)⁻¹ = 0⟩) (c := fun k => (1 - (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x] ^ 2 * r⁻¹ *
        (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1))⁻¹)⁻¹) fun k => ?_)
    · dsimp only
      rw [e k]
      have w : ∀ z : ℂ, 1 + -1 * z * (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1) * r)⁻¹ =
          1 - z * r⁻¹ * (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1))⁻¹ := fun z => by
        rw [mul_inv]
        ring
      rw [w, one_mul]
      exact ⟨⟨⟨v1, ⟨⟨i2, n1⟩, r1⟩, mul_ne_zero (z0 _) r0⟩, s1 _⟩, rfl⟩
    · beta_reduce
      rw [s2, mul_pow, inv_pow, hr', hn]
      generalize ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x] ^ 2) ^ N = W at *
      have hu' : env "a" + W * env "b" ≠ 0 := by rwa [mul_comm W]
      have h3 : 1 - W * (-1 * env "a" * (env "b")⁻¹)⁻¹ = (env "a" + env "b" * W) * (env "a")⁻¹ := by
        field_simp
        ring
      rw [h3]
      field_simp⟩

theorem rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting.heads rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting.heads, imaginaryUnit, finiteSum], fun E hE => by
    have L := InterpretationLaws.complexWithHeads E
    have hS := hE finiteSum (by simp [rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting.heads]) _ rfl
    obtain ⟨i1, i2⟩ := imaginaryUnit_complex (by simp [rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting.heads]) hE
    refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
    simp only [rubi09_04Version4_16Rule020OneOverBinomialInFunctionRewriting] at hc hF ⊢
    read_powers at hc hF ⊢
    simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
    read_rule
    simp only [toInt?_neg_one, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
      zpow_neg, zpow_ofNat, pow_one] at hc hF ⊢
    obtain ⟨⟨m, hm⟩, n0, ⟨r1, pr⟩, b0, hr⟩ := hc
    obtain ⟨⟨v1, pv⟩, hu⟩ := hF
    obtain ⟨N, NP, hN⟩ := (PolynomialLawsNearPoint.complexWithHeads E).exists_pos_nat_eq_of_int_pos m hm n0
    have hn : env "n" = N := by linear_combination hN
    have N0 : N ≠ 0 := NP.ne'
    have NC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N0
    have r0 := L.pow.ne_zero _ _ pr
    have a0 : env "a" ≠ 0 := fun h => L.alg.ne_zero _ _ pr (by rw [hr, h, mul_zero, zero_mul])
    have hv : (PowerExtension.complexWithHeads E).pow ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x]) (env "n") = ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x]) ^ N := by
      rw [hn]; exact by exact_mod_cast L.pow.pow_int _ (N : ℤ)
    have hr' : ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "r" [env "a", env "b", env "n"]) ^ N = -1 * env "a" * (env "b")⁻¹ := by
      rw [← hr, hn]; exact_mod_cast (L.pow.pow_int _ (N : ℤ)).symm
    rw [hv] at hu ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "r" [env "a", env "b", env "n"] = r at *
    have hy : ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x] * r⁻¹) ^ N ≠ 1 := fun h => hu (by
      rw [mul_pow, inv_pow, hr'] at h
      field_simp at h
      linear_combination -h)
    obtain ⟨s1, s2⟩ := sum_inv_one_sub_mul_inv_primitive_root_pow N0 (Complex.isPrimitiveRoot_exp N N0) hy
    have e : ∀ k : ℕ, (FieldInterpretation.complex.withHeadInterpretation E).exp ((FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] *
        (FieldInterpretation.complex.withHeadInterpretation E).pi * (2 * ((k : ℂ) + 1) * (env "n")⁻¹)) =
        Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1) := fun k => by
      change Complex.exp (E.head _ _ * Real.pi * _) = _
      rw [i1]
      exact exp_I_mul_pi_mul_eq_exp_pow (k + 1) (by rw [hn]; push_cast; field_simp; try ring)
    have n1 : env "n" ≠ 0 := by simpa [hn] using NC
    have z0 : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I / N) ^ k ≠ 0 := fun k => pow_ne_zero _ (Complex.exp_ne_zero _)
    refine (fun fs => ⟨fs.1, by simpa using ⟨a0, n1⟩, (congrArg (fun S => 1 * (env "a" * env "n")⁻¹ * S) fs.2).trans ?_⟩)
      (finiteSum_from_one_eq_sum_range hS N hn (g := ⟨fun k => 1 * (1 + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x] * ((FieldInterpretation.complex.withHeadInterpretation E).exp
        ((FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] * (FieldInterpretation.complex.withHeadInterpretation E).pi *
          (2 * k * (env "n")⁻¹)) * r)⁻¹)⁻¹, fun k =>
        ((FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "v" [x] ∧ (((FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] ∧ ¬env "n" = 0) ∧
          (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "r" [env "a", env "b", env "n"]) ∧ ¬(FieldInterpretation.complex.withHeadInterpretation E).exp ((FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] * (FieldInterpretation.complex.withHeadInterpretation E).pi *
          (2 * k * (env "n")⁻¹)) * r = 0) ∧
        ¬1 + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x] * ((FieldInterpretation.complex.withHeadInterpretation E).exp ((FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] * (FieldInterpretation.complex.withHeadInterpretation E).pi *
          (2 * k * (env "n")⁻¹)) * r)⁻¹ = 0⟩) (c := fun k => (1 - (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x] * r⁻¹ *
        (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1))⁻¹)⁻¹) fun k => ?_)
    · dsimp only
      rw [e k]
      have w : ∀ z : ℂ, 1 + -1 * z * (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1) * r)⁻¹ =
          1 - z * r⁻¹ * (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1))⁻¹ := fun z => by
        rw [mul_inv]
        ring
      rw [w, one_mul]
      exact ⟨⟨⟨v1, ⟨⟨i2, n1⟩, r1⟩, mul_ne_zero (z0 _) r0⟩, s1 _⟩, rfl⟩
    · beta_reduce
      rw [s2, mul_pow, inv_pow, hr', hn]
      generalize ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [x]) ^ N = W at *
      have hu' : env "a" + W * env "b" ≠ 0 := by rwa [mul_comm W]
      have h3 : 1 - W * (-1 * env "a" * (env "b")⁻¹)⁻¹ = (env "a" + env "b" * W) * (env "a")⁻¹ := by
        field_simp
        ring
      rw [h3]
      field_simp⟩

end

end OSR.Rubi
