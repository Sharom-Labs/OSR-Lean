module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules008To022AndUnreleasedRules067To070
public import OSR.Toolkit.BinomialPartialFractions
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.BinomialFractionGoals
import OSR.Toolkit.BinomialFractionResults

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: results that are a finite sum over the roots of `a + b x^n` -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_01Rule008OneOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule008OneOverBinomialExpansion.conditions rubi01_01_03_01Rule008OneOverBinomialExpansion.body rubi01_01_03_01Rule008OneOverBinomialExpansion.result rubi01_01_03_01Rule008OneOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule008OneOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.exists_eq_odd_natCast hi hn
  simp only [pN] at hF hrel ⊢
  have R := monomial_div_odd_binomial_eq_partial_fractions (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := 0) (by omega) r0 (by simp)
    (by exact hrel) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r - s * c k 1 * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem rubi01_01_03_01Rule008OneOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule008OneOverBinomialExpansion.heads rubi01_01_03_01Rule008OneOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule008OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01Rule008OneOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_01Rule008OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01Rule008OneOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_01Rule008OneOverBinomialExpansion.heads rubi01_01_03_01Rule008OneOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule008OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01Rule008OneOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_01Rule008OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion.conditions rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion.body rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion.result rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.exists_eq_odd_natCast hi hn
  simp only [pN] at hF hrel ⊢
  have R := monomial_div_odd_binomial_eq_partial_fractions (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := 0) (by omega) r0 (by simp)
    (by exact hrel) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r - s * c k 1 * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion.heads rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion.heads rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_01UnreleasedRule067OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01Rule009OneOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule009OneOverBinomialExpansion.conditions rubi01_01_03_01Rule009OneOverBinomialExpansion.body rubi01_01_03_01Rule009OneOverBinomialExpansion.result rubi01_01_03_01Rule009OneOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule009OneOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.exists_eq_odd_natCast hi hn
  simp only [pN] at hF hrel ⊢
  have R := monomial_div_odd_binomial_eq_partial_fractions_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := 0) (by omega) r0 (by simp)
    (by rw [hrel]; ring) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r + s * c k 1 * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem rubi01_01_03_01Rule009OneOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule009OneOverBinomialExpansion.heads rubi01_01_03_01Rule009OneOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule009OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01Rule009OneOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_01Rule009OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01Rule009OneOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_01Rule009OneOverBinomialExpansion.heads rubi01_01_03_01Rule009OneOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule009OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01Rule009OneOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_01Rule009OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion.conditions rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion.body rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion.result rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.exists_eq_odd_natCast hi hn
  simp only [pN] at hF hrel ⊢
  have R := monomial_div_odd_binomial_eq_partial_fractions_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := 0) (by omega) r0 (by simp)
    (by rw [hrel]; ring) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r + s * c k 1 * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion.heads rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion.heads rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_01UnreleasedRule068OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01Rule010OneOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule010OneOverBinomialExpansion.conditions rubi01_01_03_01Rule010OneOverBinomialExpansion.body rubi01_01_03_01Rule010OneOverBinomialExpansion.result rubi01_01_03_01Rule010OneOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule010OneOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.exists_eq_twice_odd_natCast hi hn
  simp only [pN] at hF hrel ⊢
  have R := monomial_div_twice_odd_binomial_eq_partial_fractions_pos (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := 0) (by omega) r0 (by simp)
    (by exact hrel) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r - s * c k 1 * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r + s * c k 1 * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem rubi01_01_03_01Rule010OneOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule010OneOverBinomialExpansion.heads rubi01_01_03_01Rule010OneOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule010OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01Rule010OneOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_01Rule010OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01Rule010OneOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_01Rule010OneOverBinomialExpansion.heads rubi01_01_03_01Rule010OneOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule010OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01Rule010OneOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_01Rule010OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion.conditions rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion.body rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion.result rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.exists_eq_twice_odd_natCast hi hn
  simp only [pN] at hF hrel ⊢
  have R := monomial_div_twice_odd_binomial_eq_partial_fractions_pos (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := 0) (by omega) r0 (by simp)
    (by exact hrel) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r - s * c k 1 * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r + s * c k 1 * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion.heads rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion.heads rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_01UnreleasedRule069OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01Rule011OneOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule011OneOverBinomialExpansion.conditions rubi01_01_03_01Rule011OneOverBinomialExpansion.body rubi01_01_03_01Rule011OneOverBinomialExpansion.result rubi01_01_03_01Rule011OneOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule011OneOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.exists_eq_twice_odd_natCast hi hn
  simp only [pN] at hF hrel ⊢
  have R := monomial_div_twice_odd_binomial_eq_partial_fractions_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := 0) (by omega) r0 (by simp)
    (by rw [hrel]; ring) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * (k + 1)) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r - s * c k 1 * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r + s * c k 1 * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem rubi01_01_03_01Rule011OneOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule011OneOverBinomialExpansion.heads rubi01_01_03_01Rule011OneOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule011OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01Rule011OneOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_01Rule011OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01Rule011OneOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_01Rule011OneOverBinomialExpansion.heads rubi01_01_03_01Rule011OneOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule011OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01Rule011OneOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_01Rule011OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion.conditions rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion.body rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion.result rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨dr0, r0⟩, ⟨-, ⟨ds0, -⟩, hrel⟩, ⟨i, hi⟩, hn⟩ := hc
  obtain ⟨M, rfl⟩ := L.exists_eq_twice_odd_natCast hi hn
  simp only [pN] at hF hrel ⊢
  have R := monomial_div_twice_odd_binomial_eq_partial_fractions_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := 0) (by omega) r0 (by simp)
    (by rw [hrel]; ring) hF.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * (k + 1)) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have c0 : ∀ k, c k 0 = 1 := fun k => by rw [hcd]; simpa using C.zero
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, c0, one_mul, mul_one, pow_one] at h3
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r - s * c k 1 * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r + s * c k 1 * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero a0' n0
      | exact dN _ _ (by norm_num)

  · refine Eq.trans ?_ (h3.symm.trans (by push_cast; ring))
    push_cast
    ring

theorem rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion.heads rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion.heads rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_01UnreleasedRule070OneOverBinomialExpansion.heads]) _ rfl)⟩

end

end OSR.Rubi
