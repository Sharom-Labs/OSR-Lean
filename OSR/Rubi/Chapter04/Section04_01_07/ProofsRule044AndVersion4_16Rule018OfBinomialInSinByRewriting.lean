module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedRule044AndVersion4_16Rule018
import Mathlib.RingTheory.RootsOfUnity.Complex
import OSR.Toolkit.BinomialFractionSums
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.LinearCombinationSums
import OSR.Toolkit.RootOfUnitySums
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.7: `∫ 1/(a + b sin(e+f*x)^n) dx` as a sum over the roots of unity -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

/-- Instance: `a = -1`, `b = f = 1`, `e = x = 0`, `n = 2`, and `r(a,b,n) = 1`. -/
theorem rubi04_01_07Rule044OneOverBinomialInSinRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_07Rule044OneOverBinomialInSinRewriting.heads rubi04_01_07Rule044OneOverBinomialInSinRewriting .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule044OneOverBinomialInSinRewriting.heads, imaginaryUnit, finiteSum], ?_⟩
  intro E hE
  have L := InterpretationLaws.complexWithHeads E
  have hS := hE finiteSum (by simp [rubi04_01_07Rule044OneOverBinomialInSinRewriting.heads]) _ rfl
  obtain ⟨i1, i2⟩ := imaginaryUnit_complex (by simp [rubi04_01_07Rule044OneOverBinomialInSinRewriting.heads]) hE
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_07Rule044OneOverBinomialInSinRewriting] at hc hF ⊢
  read_powers at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
  read_rule
  have h2 : (FieldInterpretation.complex.withHeadInterpretation E).toInt? 2 = some 2 := toInt_nat _ 2 (by norm_num)
  simp only [toInt?_neg_one, h2, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const,
    IsEmpty.forall_iff, true_and, and_true, zpow_neg, true_or, zpow_ofNat, pow_one, L.pow.pow_neg_one] at hc hF ⊢
  obtain ⟨⟨m, hm⟩, n0, ⟨⟨r1, pr⟩, _, hr⟩, a0, b0, hf⟩ := hc
  have hu := hF.2
  obtain ⟨K, K0, hK⟩ := (PolynomialLawsNearPoint.complexWithHeads E).exists_pos_nat_eq_of_int_pos (2 * m) (by push_cast; linear_combination 2 * hm) n0
  have hKm : (K : ℤ) = 2 * m := by exact_mod_cast (by linear_combination 2 * hm - hK : (K : ℂ) = 2 * m)
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ m)
  have N0 : N ≠ 0 := by omega
  have hN : env "n" * 2⁻¹ = N := by exact_mod_cast hm
  have hn : env "n" = 2 * N := by linear_combination 2 * hN
  have NC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N0
  have r0 := L.pow.ne_zero _ _ pr
  set S := (FieldInterpretation.complex.withHeadInterpretation E).sin (env "e" + env "f" * x)
  have hv : (PowerExtension.complexWithHeads E).pow S (env "n") = (S ^ 2) ^ N := by
    rw [hn]; exact by
      have := L.pow.pow_int S (2 * N : ℤ)
      push_cast at this
      rw [this, zpow_mul]; norm_cast
  have hr' : ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "r" [env "a", env "b", env "n"]) ^ N = -1 * env "a" * (env "b")⁻¹ := by
    rw [← hr, hN]; exact_mod_cast (L.pow.pow_int _ (N : ℤ)).symm
  rw [hv] at hu ⊢
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "r" [env "a", env "b", env "n"] = r at *
  have hy : (S ^ 2 * r⁻¹) ^ N ≠ 1 := fun h => hu (by
    rw [mul_pow, inv_pow, hr'] at h
    field_simp at h
    linear_combination -h)
  obtain ⟨s1, s2⟩ := sum_inv_one_sub_mul_inv_primitive_root_pow N0 (Complex.isPrimitiveRoot_exp N N0) hy
  have e : ∀ k : ℕ, (FieldInterpretation.complex.withHeadInterpretation E).exp ((FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] *
      (FieldInterpretation.complex.withHeadInterpretation E).pi * (4 * ((k : ℂ) + 1) * (env "n")⁻¹)) =
      Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1) := fun k => by
    change Complex.exp (E.head _ _ * Real.pi * _) = _
    rw [i1]
    exact exp_I_mul_pi_mul_eq_exp_pow (k + 1) (by rw [hn]; push_cast; field_simp; ring)
  have n1 : env "n" ≠ 0 := by simpa [hn] using NC
  have z0 : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I / N) ^ k ≠ 0 := fun k => pow_ne_zero _ (Complex.exp_ne_zero _)
  refine (fun fs => ⟨fs.1, by simpa using ⟨a0, n1⟩, (congrArg (fun S => 2 * (env "a" * env "n")⁻¹ * S) fs.2).trans ?_⟩)
    (finiteSum_from_one_eq_sum_range hS N hN (g := ⟨fun k => (1 + -1 * S ^ 2 * ((FieldInterpretation.complex.withHeadInterpretation E).exp
      ((FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] * (FieldInterpretation.complex.withHeadInterpretation E).pi *
        (4 * k * (env "n")⁻¹)) * r)⁻¹)⁻¹, fun k =>
      ((((FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] ∧ ¬env "n" = 0) ∧
        (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "r" [env "a", env "b", env "n"]) ∧ ¬(FieldInterpretation.complex.withHeadInterpretation E).exp ((FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] * (FieldInterpretation.complex.withHeadInterpretation E).pi *
        (4 * k * (env "n")⁻¹)) * r = 0) ∧
      ¬1 + -1 * S ^ 2 * ((FieldInterpretation.complex.withHeadInterpretation E).exp ((FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] * (FieldInterpretation.complex.withHeadInterpretation E).pi *
        (4 * k * (env "n")⁻¹)) * r)⁻¹ = 0⟩) (c := fun k => (1 - S ^ 2 * r⁻¹ *
      (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1))⁻¹)⁻¹) fun k => ?_)
  · dsimp only
    rw [e k]
    have w : ∀ z : ℂ, 1 + -1 * z * (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1) * r)⁻¹ =
        1 - z * r⁻¹ * (Complex.exp (2 * Real.pi * Complex.I / N) ^ (k + 1))⁻¹ := fun z => by
      rw [mul_inv]
      ring
    rw [w]
    exact ⟨⟨⟨⟨⟨i2, n1⟩, r1⟩, mul_ne_zero (z0 _) r0⟩, s1 _⟩, rfl⟩
  · rw [s2, mul_pow, inv_pow, hr', hn]
    set W := (S ^ 2) ^ N
    have hu' : env "a" + W * env "b" ≠ 0 := by rwa [mul_comm W]
    have h3 : 1 - W * (-1 * env "a" * (env "b")⁻¹)⁻¹ = (env "a" + env "b" * W) * (env "a")⁻¹ := by
      field_simp
      ring
    rw [h3]
    field_simp

/-- Instance: `a = -1`, `b = f = 1`, `e = x = 0`, `n = 2`, and `r(a,b,n) = 1`. -/
theorem rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewriting.heads rubi04_01_07Version4_16Rule018OneOverBinomialInSinRewriting .complex :=
  rubi04_01_07Rule044OneOverBinomialInSinRewriting_holds_off_all_cuts

end

end OSR.Rubi
