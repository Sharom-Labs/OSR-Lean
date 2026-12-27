module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules035To046AndUnreleasedRules112To115
public import OSR.Toolkit.BinomialPartialFractions
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.BinomialFractionGoals
import OSR.Toolkit.BinomialFractionResults

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.2: results that are a finite sum over the roots of `a + b x^n` -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_02Rule035XPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule035XPowerOverBinomialExpansion.conditions rubi01_01_03_02Rule035XPowerOverBinomialExpansion.body rubi01_01_03_02Rule035XPowerOverBinomialExpansion.result rubi01_01_03_02Rule035XPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule035XPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · refine (L.lt_intCast 0 j' ?_).le
      rwa [Int.cast_zero, ← hj']
    · have : (j' : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hj', hm]; simp
      exact (Int.cast_injective this).ge
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = (l : 𝕜) := by rw [hj']; simp
  obtain ⟨M, rfl⟩ := L.exists_eq_odd_natCast hi hn
  have hl : l < 2 * M + 1 := by
    have := L.lt_intCast l (2 * M + 1 : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u ((l : 𝕜) + 1) = u ^ (l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u ((l : 𝕜) + 1) := fun u hu => by
    simpa using dN u (l + 1) hu
  simp only [pN, p1] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_mul_pow_eq_mul_pow (Nat.succ_ne_zero _) a0 s0 (N := 2 * M + 1) hrel
  have q0 : -1 * r ≠ 0 := mul_ne_zero (by norm_num) r0
  have R := monomial_div_odd_binomial_eq_partial_fractions (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := l) hl r0 (pow_ne_zero _ s0)
    (by exact hrel) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * (l : 𝕜) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k l := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * ((l : 𝕜) + 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k (l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r * c k l - s * c k (l + 1) * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · have hs := pow_ne_zero (l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d1 _ q0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem rubi01_01_03_02Rule035XPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule035XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule035XPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule035XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02Rule035XPowerOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_02Rule035XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule035XPowerOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule035XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule035XPowerOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule035XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02Rule035XPowerOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_02Rule035XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion.conditions rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion.body rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion.result rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · refine (L.lt_intCast 0 j' ?_).le
      rwa [Int.cast_zero, ← hj']
    · have : (j' : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hj', hm]; simp
      exact (Int.cast_injective this).ge
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = (l : 𝕜) := by rw [hj']; simp
  obtain ⟨M, rfl⟩ := L.exists_eq_odd_natCast hi hn
  have hl : l < 2 * M + 1 := by
    have := L.lt_intCast l (2 * M + 1 : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u ((l : 𝕜) + 1) = u ^ (l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u ((l : 𝕜) + 1) := fun u hu => by
    simpa using dN u (l + 1) hu
  simp only [pN, p1] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_mul_pow_eq_mul_pow (Nat.succ_ne_zero _) a0 s0 (N := 2 * M + 1) hrel
  have q0 : -1 * r ≠ 0 := mul_ne_zero (by norm_num) r0
  have R := monomial_div_odd_binomial_eq_partial_fractions (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := l) hl r0 (pow_ne_zero _ s0)
    (by exact hrel) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * (l : 𝕜) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k l := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * ((l : 𝕜) + 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k (l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r * c k l - s * c k (l + 1) * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · have hs := pow_ne_zero (l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d1 _ q0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion.heads rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion.heads rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_02UnreleasedRule112XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule036XPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule036XPowerOverBinomialExpansion.conditions rubi01_01_03_02Rule036XPowerOverBinomialExpansion.body rubi01_01_03_02Rule036XPowerOverBinomialExpansion.result rubi01_01_03_02Rule036XPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule036XPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · refine (L.lt_intCast 0 j' ?_).le
      rwa [Int.cast_zero, ← hj']
    · have : (j' : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hj', hm]; simp
      exact (Int.cast_injective this).ge
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = (l : 𝕜) := by rw [hj']; simp
  obtain ⟨M, rfl⟩ := L.exists_eq_odd_natCast hi hn
  have hl : l < 2 * M + 1 := by
    have := L.lt_intCast l (2 * M + 1 : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u ((l : 𝕜) + 1) = u ^ (l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u ((l : 𝕜) + 1) := fun u hu => by
    simpa using dN u (l + 1) hu
  simp only [pN, p1] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_mul_pow_eq_mul_pow (Nat.succ_ne_zero _) (mul_ne_zero (by norm_num) a0) s0 (N := 2 * M + 1) (a' := -1 * a) hrel
  have q0 : -1 * r ≠ 0 := mul_ne_zero (by norm_num) r0
  have R := monomial_div_odd_binomial_eq_partial_fractions_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := l) hl r0 (pow_ne_zero _ s0)
    (by rw [hrel]; ring) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * (l : 𝕜) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k l := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * ((l : 𝕜) + 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k (l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine sub_mul_finiteSum_defined_and_eq hS M (fun k => (r * c k l + s * c k (l + 1) * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · have hs := pow_ne_zero (l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d1 _ q0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem rubi01_01_03_02Rule036XPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule036XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule036XPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule036XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02Rule036XPowerOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_02Rule036XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule036XPowerOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule036XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule036XPowerOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule036XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02Rule036XPowerOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_02Rule036XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion.conditions rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion.body rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion.result rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · refine (L.lt_intCast 0 j' ?_).le
      rwa [Int.cast_zero, ← hj']
    · have : (j' : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hj', hm]; simp
      exact (Int.cast_injective this).ge
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = (l : 𝕜) := by rw [hj']; simp
  obtain ⟨M, rfl⟩ := L.exists_eq_odd_natCast hi hn
  have hl : l < 2 * M + 1 := by
    have := L.lt_intCast l (2 * M + 1 : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u ((l : 𝕜) + 1) = u ^ (l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u ((l : 𝕜) + 1) := fun u hu => by
    simpa using dN u (l + 1) hu
  simp only [pN, p1] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_mul_pow_eq_mul_pow (Nat.succ_ne_zero _) (mul_ne_zero (by norm_num) a0) s0 (N := 2 * M + 1) (a' := -1 * a) hrel
  have q0 : -1 * r ≠ 0 := mul_ne_zero (by norm_num) r0
  have R := monomial_div_odd_binomial_eq_partial_fractions_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (j := l) hl r0 (pow_ne_zero _ s0)
    (by rw [hrel]; ring) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * M + 1)))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * M + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * (l : 𝕜) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k l := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * ((l : 𝕜) + 1) * I.pi * ((2 * M + 1 : ℕ) : 𝕜)⁻¹) = c k (l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine sub_mul_finiteSum_defined_and_eq hS M (fun k => (r * c k l + s * c k (l + 1) * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => h2 k (by linear_combination h)
  · have hs := pow_ne_zero (l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d1 _ q0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion.heads rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion.heads rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_02UnreleasedRule113XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule037XPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule037XPowerOverBinomialExpansion.conditions rubi01_01_03_02Rule037XPowerOverBinomialExpansion.body rubi01_01_03_02Rule037XPowerOverBinomialExpansion.result rubi01_01_03_02Rule037XPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule037XPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hm2 : m = ((2 * j' : ℤ) : 𝕜) := by
    push_cast; rw [← hj']; field_simp
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · have := L.lt_intCast 0 (2 * j') (by rwa [Int.cast_zero, ← hm2])
      omega
    · have : ((2 * j' : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hm2, hm]; simp
      have := Int.cast_injective this
      omega
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = ((2 * l : ℕ) : 𝕜) := by rw [hm2]; push_cast; rfl
  obtain ⟨M, rfl⟩ := L.exists_eq_twice_odd_natCast hi hn
  have hl : 2 * l < 2 * (2 * M + 1) := by
    have := L.lt_intCast (2 * l : ℕ) (2 * (2 * M + 1) : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 1) = u ^ (2 * l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 1) := fun u hu => by
    simpa using dN u (2 * l + 1) hu
  have p2 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 2) = u ^ (2 * l + 2) := fun u => by rw [← pN]; push_cast; rfl
  have d2 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 2) := fun u hu => by
    simpa using dN u (2 * l + 2) hu
  have half : ((2 * l : ℕ) : 𝕜) * 2⁻¹ = l := by push_cast; field_simp
  simp only [half, pN, p1, p2] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_mul_pow_eq_mul_pow (Nat.succ_ne_zero _) a0 s0 (N := 2 * (2 * M + 1)) hrel
  have R := monomial_div_twice_odd_binomial_eq_partial_fractions_pos (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := l) (by omega) r0 (pow_ne_zero _ s0)
    (by exact hrel) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * ((2 * l : ℕ) : 𝕜) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * (((2 * l : ℕ) : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r * c k (2 * l) - s * c k (2 * l + 1) * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r * c k (2 * l) + s * c k (2 * l + 1) * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · have hs := pow_ne_zero (2 * l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d2 _ r0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem rubi01_01_03_02Rule037XPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule037XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule037XPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule037XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02Rule037XPowerOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_02Rule037XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule037XPowerOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule037XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule037XPowerOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule037XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02Rule037XPowerOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_02Rule037XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion.conditions rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion.body rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion.result rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hm2 : m = ((2 * j' : ℤ) : 𝕜) := by
    push_cast; rw [← hj']; field_simp
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · have := L.lt_intCast 0 (2 * j') (by rwa [Int.cast_zero, ← hm2])
      omega
    · have : ((2 * j' : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hm2, hm]; simp
      have := Int.cast_injective this
      omega
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = ((2 * l : ℕ) : 𝕜) := by rw [hm2]; push_cast; rfl
  obtain ⟨M, rfl⟩ := L.exists_eq_twice_odd_natCast hi hn
  have hl : 2 * l < 2 * (2 * M + 1) := by
    have := L.lt_intCast (2 * l : ℕ) (2 * (2 * M + 1) : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 1) = u ^ (2 * l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 1) := fun u hu => by
    simpa using dN u (2 * l + 1) hu
  have p2 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 2) = u ^ (2 * l + 2) := fun u => by rw [← pN]; push_cast; rfl
  have d2 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 2) := fun u hu => by
    simpa using dN u (2 * l + 2) hu
  have half : ((2 * l : ℕ) : 𝕜) * 2⁻¹ = l := by push_cast; field_simp
  simp only [half, pN, p1, p2] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_mul_pow_eq_mul_pow (Nat.succ_ne_zero _) a0 s0 (N := 2 * (2 * M + 1)) hrel
  have R := monomial_div_twice_odd_binomial_eq_partial_fractions_pos (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := l) (by omega) r0 (pow_ne_zero _ s0)
    (by exact hrel) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * k + 1) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * ((2 * l : ℕ) : 𝕜) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos ((2 * ((k : 𝕜) + 1) + -1 * 1) * (((2 * l : ℕ) : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r * c k (2 * l) - s * c k (2 * l + 1) * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r * c k (2 * l) + s * c k (2 * l + 1) * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · have hs := pow_ne_zero (2 * l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d2 _ r0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion.heads rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion.heads rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_02UnreleasedRule114XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule038XPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule038XPowerOverBinomialExpansion.conditions rubi01_01_03_02Rule038XPowerOverBinomialExpansion.body rubi01_01_03_02Rule038XPowerOverBinomialExpansion.result rubi01_01_03_02Rule038XPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02Rule038XPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hm2 : m = ((2 * j' : ℤ) : 𝕜) := by
    push_cast; rw [← hj']; field_simp
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · have := L.lt_intCast 0 (2 * j') (by rwa [Int.cast_zero, ← hm2])
      omega
    · have : ((2 * j' : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hm2, hm]; simp
      have := Int.cast_injective this
      omega
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = ((2 * l : ℕ) : 𝕜) := by rw [hm2]; push_cast; rfl
  obtain ⟨M, rfl⟩ := L.exists_eq_twice_odd_natCast hi hn
  have hl : 2 * l < 2 * (2 * M + 1) := by
    have := L.lt_intCast (2 * l : ℕ) (2 * (2 * M + 1) : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 1) = u ^ (2 * l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 1) := fun u hu => by
    simpa using dN u (2 * l + 1) hu
  have p2 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 2) = u ^ (2 * l + 2) := fun u => by rw [← pN]; push_cast; rfl
  have d2 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 2) := fun u hu => by
    simpa using dN u (2 * l + 2) hu
  have half : ((2 * l : ℕ) : 𝕜) * 2⁻¹ = l := by push_cast; field_simp
  simp only [half, pN, p1, p2] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_mul_pow_eq_mul_pow (Nat.succ_ne_zero _) (mul_ne_zero (by norm_num) a0) s0 (N := 2 * (2 * M + 1)) (a' := -1 * a) hrel
  have R := monomial_div_twice_odd_binomial_eq_partial_fractions_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := l) (by omega) r0 (pow_ne_zero _ s0)
    (by rw [hrel]; ring) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * (k + 1)) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * ((2 * l : ℕ) : 𝕜) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * (((2 * l : ℕ) : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r * c k (2 * l) - s * c k (2 * l + 1) * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r * c k (2 * l) + s * c k (2 * l + 1) * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · have hs := pow_ne_zero (2 * l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d2 _ r0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem rubi01_01_03_02Rule038XPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule038XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule038XPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule038XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02Rule038XPowerOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_02Rule038XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule038XPowerOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule038XPowerOverBinomialExpansion.heads rubi01_01_03_02Rule038XPowerOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule038XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02Rule038XPowerOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_02Rule038XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) (C : CosineSums I)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion.conditions rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion.body rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion.result rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    toInt?_ofNat, Option.some.injEq, exists_eq_left', L.pow.pow_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_or, IsEmpty.forall_iff,
    Bool.false_and, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  generalize I.ext.fn "r" [a, b, n] = r, I.ext.fn "s" [a, b, n] = s,
    I.ext.fnDefined "r" [a, b, n] = dr, I.ext.fnDefined "s" [a, b, n] = ds at *
  have pN : ∀ (u : 𝕜) (k : ℕ), P.pow u (k : 𝕜) = u ^ k := fun u k => by simpa using L.pow.pow_int u k
  have dN : ∀ (u : 𝕜) (k : ℕ), u ≠ 0 → P.powDefined u (k : 𝕜) := fun u k hu => by
    simpa using L.pow.int_defined u k hu
  obtain ⟨⟨ds0, s0⟩, ⟨⟨dr0, -⟩, -, hrel⟩, ⟨i, hi⟩, hn, a0, ⟨j', hj'⟩, hm, hmn⟩ := hc
  have hm2 : m = ((2 * j' : ℤ) : 𝕜) := by
    push_cast; rw [← hj']; field_simp
  have hj0 : 0 ≤ j' := by
    rcases hm with hm | hm
    · have := L.lt_intCast 0 (2 * j') (by rwa [Int.cast_zero, ← hm2])
      omega
    · have : ((2 * j' : ℤ) : 𝕜) = ((0 : ℤ) : 𝕜) := by rw [← hm2, hm]; simp
      have := Int.cast_injective this
      omega
  obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  obtain rfl : m = ((2 * l : ℕ) : 𝕜) := by rw [hm2]; push_cast; rfl
  obtain ⟨M, rfl⟩ := L.exists_eq_twice_odd_natCast hi hn
  have hl : 2 * l < 2 * (2 * M + 1) := by
    have := L.lt_intCast (2 * l : ℕ) (2 * (2 * M + 1) : ℕ) (by rw [Int.cast_natCast, Int.cast_natCast]; exact hmn)
    exact_mod_cast this
  have p1 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 1) = u ^ (2 * l + 1) := fun u => by rw [← pN]; push_cast; rfl
  have d1 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 1) := fun u hu => by
    simpa using dN u (2 * l + 1) hu
  have p2 : ∀ u, P.pow u (((2 * l : ℕ) : 𝕜) + 2) = u ^ (2 * l + 2) := fun u => by rw [← pN]; push_cast; rfl
  have d2 : ∀ u, u ≠ 0 → P.powDefined u (((2 * l : ℕ) : 𝕜) + 2) := fun u hu => by
    simpa using dN u (2 * l + 2) hu
  have half : ((2 * l : ℕ) : 𝕜) * 2⁻¹ = l := by push_cast; field_simp
  simp only [half, pN, p1, p2] at hF hrel ⊢
  have r0 : r ≠ 0 := ne_zero_of_mul_pow_eq_mul_pow (Nat.succ_ne_zero _) (mul_ne_zero (by norm_num) a0) s0 (N := 2 * (2 * M + 1)) (a' := -1 * a) hrel
  have R := monomial_div_twice_odd_binomial_eq_partial_fractions_neg (I := I) (a := a) (b := b) (r := r) (s := s) (x := x) C M (l := l) (by omega) r0 (pow_ne_zero _ s0)
    (by rw [hrel]; ring) hF.2.2
  extract_lets c at R
  have hcd : ∀ (k : ℕ) (d : ℤ), c k d = I.cos (d * ((2 * (k + 1)) * (I.pi / (2 * (2 * M + 1))))) := fun _ _ => rfl
  clear_value c
  obtain ⟨a0', h1, h2, h3⟩ := R
  have n0 : ((2 * (2 * M + 1) : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have a1 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k 1 := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a2 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * ((2 * l : ℕ) : 𝕜) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  have a3 : ∀ k : ℕ, I.cos (2 * ((k : 𝕜) + 1) * (((2 * l : ℕ) : 𝕜) + 1) * I.pi * ((2 * (2 * M + 1) : ℕ) : 𝕜)⁻¹) = c k (2 * l + 1) := fun k => by
    rw [hcd]; congr 1; push_cast; ring
  refine add_mul_finiteSum_defined_and_eq hS M (fun k => (r * c k (2 * l) - s * c k (2 * l + 1) * x) * (r ^ 2 - 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹ + (r * c k (2 * l) + s * c k (2 * l + 1) * x) * (r ^ 2 + 2 * r * s * c k 1 * x + s ^ 2 * x ^ 2)⁻¹)
    (by push_cast; ring)
    ⟨⟨dr0, ds0⟩, fun h => h1 (by linear_combination h)⟩ (fun k => ?_) ?_ ?_
  · simp only [a1, a2, a3]
    refine ⟨?_, by first | trivial | ring⟩
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact fun h => (h2 k).1 (by linear_combination h)
      | exact fun h => (h2 k).2 (by linear_combination h)
  · have hs := pow_ne_zero (2 * l) s0
    repeat' apply And.intro
    all_goals first
      | assumption
      | exact mul_ne_zero (mul_ne_zero a0' n0) hs
      | exact mul_ne_zero a0' n0
      | exact dN _ _ s0
      | exact dN _ _ (by norm_num)
      | exact d1 _ r0
      | exact d2 _ r0
  · refine Eq.trans ?_ h3.symm
    push_cast
    ring

theorem rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion.heads rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion_holds_of_laws (.realWithHeads E) (.real E) (hE Heads.finiteSum (by simp [rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion.heads]) _ rfl)⟩

theorem rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion.heads rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion.heads, Heads.finiteSum], fun E hE =>
    rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion_holds_of_laws (.complexWithHeads E) (.complex E) (hE Heads.finiteSum (by simp [rubi01_01_03_02UnreleasedRule115XPowerOverBinomialExpansion.heads]) _ rfl)⟩

end

end OSR.Rubi
