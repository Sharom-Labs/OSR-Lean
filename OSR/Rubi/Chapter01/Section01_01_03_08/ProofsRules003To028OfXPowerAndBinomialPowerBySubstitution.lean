module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules003To028
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombinationSums
import OSR.Toolkit.PowerSuccSubstitution
import OSR.Toolkit.RootLeaves
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_03_08Rule028XPowerTimesPolynomialTimesBinomialPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule028XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads rubi01_01_03_08Rule028XPowerTimesPolynomialTimesBinomialPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule028XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_03_08Rule028XPowerTimesPolynomialTimesBinomialPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule028XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads rubi01_01_03_08Rule028XPowerTimesPolynomialTimesBinomialPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule028XPowerTimesPolynomialTimesBinomialPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.x rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.conditions rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.body rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.result
      rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 5) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i :=
    0) rfl)) hn) (.fn _ (.cons .pow_eq_var_of_power_substitution .nil))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))

theorem rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_01_03_08Rule006XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.x rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.conditions rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.body rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.result
      rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => add_one_ne_zero_of_ne_neg_one_condition (hc _
  (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc v hv => .mul_right (.mul_of_left_is_factor (fun _ => eval_power_self) (.fn _ (.cons
    .power_succ_self .nil))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv
    (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 1) rfl))) trivial rfl))) (.var rfl) (by
    decide))

theorem rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_01_03_08Rule004XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.x rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.conditions rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.body rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.result
      rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 0) rfl))).1)
    fun env hc v hv => .mul_right (.mul_of_left_is_factor (fun _ => eval_power_self) (.fn _ (.cons
    (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 0) rfl))) trivial rfl)
    .nil))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc
    _ (List.mem_of_getElem? (i := 0) rfl))) trivial rfl))) (.var rfl) (by decide))

theorem rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.heads rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_01_03_08Rule026XPowerTimesPolynomialInXPowerTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.x rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.conditions rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.body rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.result
      rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.integrals rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.any_power_of_root_substitution K L r) (.fn _ (.cons (.variable_of_root_substitution K r)
    .nil))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_08Rule024XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads]) _ rfl)⟩

end

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.x rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.conditions rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.body rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.result
      rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.integrals rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"a", "b", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_mul_base_pow_of_root_substitution K r (.pow (.mul_variable_of_linear_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _
    (List.mem_of_getElem? (i := 7) rfl)))) (.var rfl) (by decide)) (.fn _ (.cons (.variable_of_linear_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl)))) .nil))

theorem rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.heads rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.heads rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_08Rule003XPowerTimesPolynomialTimesLinearPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.conditions rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.body rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.result rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨⟨s1, h1⟩, ⟨k, hk⟩, hk0, ⟨-, h3⟩, hc0, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨hm, -⟩, h4, h5⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  dsimp only at hN
  obtain ⟨K, hK, hn'⟩ := L.exists_pos_nat_eq_of_int_pos k hk hk0
  have hn : n = 2 * (K : 𝕜) := by linear_combination 2 * hn'
  have h0 : ∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True) := ⟨-1, rfl, fun _ => trivial⟩
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  rw [and_iff_right (Or.inl h0)]
  have hd := L.lt_natCast _ (2 * K) (by
    rw [← hN, Nat.cast_mul, Nat.cast_ofNat, ← hn]; exact h3)
  refine mul_finiteSum_eq_of_finiteSum_eq (E := I.ext) (Y := I.ext.fn "Pq" [x] * (a + b * P.pow x n)⁻¹) ?_ ?_ ?_
  · exact hm
  · ring
  refine finiteSum_pairs_eq_polynomial_mul hS hf x K hd ((a + b * P.pow x n)⁻¹) (fun j => ?_) (by rw [hi, hn]; ring)
  have c1 := coefficient_head_eq_polynomial_coeff hC hf (k := (j : 𝕜)) j rfl
  have c2 := coefficient_head_eq_polynomial_coeff hC hf (k := n * 2⁻¹ + (j : 𝕜)) (K + j) (by rw [hn']; push_cast; rfl)
  have e2 := matched_toInt_pow_eq_pow_nat I x (e := n * 2⁻¹) K hn'
  have e3 := matched_toInt_pow_eq_pow_nat I x (e := n) (2 * K) (by rw [hn]; push_cast; rfl)
  have hx := L.pow.ne_zero _ _ h4
  have e4 : P.pow x n = x ^ (2 * K) :=
    (L.pow_eq_of_zpow_eq (v := x) (e := n) (2 * K : ℕ) hx (by rw [hn]; push_cast; rfl) (zpow_natCast x _)).2
  rw [e4] at h5 ⊢
  have e5 := matched_toInt_pow_eq_pow_nat I c (e := (j : 𝕜)) j rfl
  have e6 := matched_toInt_pow_eq_pow_nat I (c * x) (e := (j : 𝕜)) j rfl
  have e7 := congrArg₂ (· * ·) e5.2 (congrArg (fun y => a + b * y) e3.2)
  have hcj := pow_ne_zero j hc0
  refine ⟨⟨⟨e6.1, ⟨s1, c1.1⟩, ⟨h0, s1, c2.1⟩, h0, e2.1⟩, ⟨e5.1, e3.1⟩, -1, rfl,
      fun _ h => mul_ne_zero hcj h5 (e7.symm.trans h)⟩, ?_⟩
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) e6.2
    (congrArg₂ (· + ·) c1.2 (congrArg₂ (· * ·) c2.2 e2.2))) (congrArg (·⁻¹) e7)).trans ?_
  dsimp only
  rw [mul_pow, mul_inv]
  field_simp

theorem rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.heads rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.heads rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_01_03_08Rule015XPowerTimesPolynomialOverBinomialRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    (hS : I.ext.GivesMeaning Heads.finiteSum.sym Heads.finiteSumMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.conditions rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.body rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.result rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, toInt?_neg_one,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨k, hk⟩, hk0, hc0, -, -, -, -, -, ⟨⟨hE, -⟩, -⟩⟩ := hc
  obtain ⟨⟨hm, -⟩, h2, h4⟩ := hF
  have hf := (hP _ _).1 h1
  have hN := exponent_head_eq_natDegree hX ⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩
  dsimp only at hN
  obtain ⟨K, hK, hn'⟩ := L.exists_pos_nat_eq_of_int_pos k hk hk0
  have hn : n = 2 * (K : 𝕜) := by linear_combination 2 * hn'
  have h0 : ∃ n : ℤ, some (-1) = some n ∧ (n < 0 → True) := ⟨-1, rfl, fun _ => trivial⟩
  have hi := (L.pow_eq_of_zpow_eq (v := (2 : 𝕜)) (e := -1) (-1) two_ne_zero (by push_cast; rfl)
    (zpow_neg_one 2)).2
  rw [and_iff_right (Or.inl h0)]
  have hK0 : (K : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hK1 : (K : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hn0 : n ≠ 0 := by rw [hn]; exact mul_ne_zero two_ne_zero hK0
  generalize hd : (Heads.polynomialOfFunction fun v => I.ext.fn "Pq" [v]).natDegree = N at hN
  refine mul_finiteSum_eq_of_finiteSum_eq (E := I.ext) (Y := I.ext.fn "Pq" [x]) ?_ ?_ ?_
  · exact ⟨hm, h2, h4⟩
  · ring
  refine finiteSum_residue_classes_eq_polynomial hS hf x K hK (fun j => coeffSumHalf I _ x (fun v => (j : 𝕜) + v * n
      * 2⁻¹) (fun v => v * n * 2⁻¹))
    (fun j => 2 * (I.ext.bind Heads.polynomialDegree.sym [fun v => I.ext.fn "Pq" [v]] [] + -1 * (j : 𝕜))
        * n⁻¹ + 1)
    (fun j => ((N : ℚ) - j) * (K : ℚ)⁻¹ + 1)
    (fun j => by rw [hN, hn]; push_cast; field_simp; ring)
    (fun j => by rw [hd]; field_simp; linarith)
    (fun j k => by
      have h := coefficient_mul_power_term hC hf x (i := (j : 𝕜) + k * n * 2⁻¹) (e := k * n * 2⁻¹) (j + k * K) (k
          * K)
        (by rw [hn]; push_cast; ring) (by rw [hn]; push_cast; ring)
      exact ⟨⟨⟨h0, h.1.1⟩, h0, h.1.2⟩, h.2⟩)
    (fun j r => ?_)
    (by rw [hi, hn]; ring)
  exact ⟨⟨⟨(matched_toInt_pow_eq_pow_nat I (c * x) j rfl).1, (matched_toInt_pow_eq_pow_nat I c j rfl).1, ⟨-1, rfl,
      fun _ h => pow_ne_zero j hc0 ((matched_toInt_pow_eq_pow_nat I c j rfl).2.symm.trans h)⟩⟩, ⟨hE, ⟨-1, rfl,
      fun _ => hn0⟩⟩, r⟩, congrArg₂ (· * ·) ((congrArg₂ (fun a b => a * b⁻¹) (matched_toInt_pow_eq_pow_nat I (c
      * x) j rfl).2
      (matched_toInt_pow_eq_pow_nat I c j rfl).2).trans (by rw [mul_pow, mul_right_comm,
          mul_inv_cancel₀ (pow_ne_zero j hc0), one_mul])) rfl⟩

theorem rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.heads rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree,
      Heads.finiteSum], fun E hE => rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl) (hE Heads.finiteSum (by simp [rubi01_01_03_08Rule017XPowerTimesPolynomialTimesBinomialPowerRewriting.heads]) _ rfl)⟩

end

end OSR.Rubi
