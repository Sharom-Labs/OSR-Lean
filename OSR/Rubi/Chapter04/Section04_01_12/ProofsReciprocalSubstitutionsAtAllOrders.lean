module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules055To094OfPowerTimesPowersOfSinOrCosOfBinomial
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionValues

@[expose] public section
noncomputable section

/-! # Reciprocal substitutions for trigonometric powers of binomial phases -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Substitute the reciprocal at every order for which the source has a value. -/
def rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders : CalculusRule := { rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution with
  id := "integration.rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders"
  conditions := [] }

theorem rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : InverseAndHalfIntegerPowerLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders.conditions rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders.body rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders.result rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders.integrals rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders, rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitution, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, variableExpression, integerExpression] at h0 ⊢
  slope_values [rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders] at h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  refine ⟨-1, .of_forall fun x hF => ?_⟩
  obtain ⟨hm, hn, hp⟩ := hF
  have x0 := L.pow.ne_zero _ _ hm
  obtain ⟨dn, en⟩ := J.inv _ _ hn
  have hi := inv_ne_zero x0
  have dm' : P.powDefined x⁻¹ (m + 2) := by
    by_cases h : ∃ k : ℤ, m = k
    · obtain ⟨k, rfl⟩ := h
      convert L.pow.int_defined _ (k + 2) hi using 1
      push_cast
      ring
    · exact J.any _ _ _ (fun k hk => h ⟨-k, by rw [Int.cast_neg]; linear_combination -hk⟩) (J.inv _ _ hm).1
  rw [one_mul, neg_one_mul, en]
  refine ⟨x0, ⟨⟨dn, hp⟩, dm', L.alg.ne_zero _ _ dm'⟩, rfl, ?_, ?_⟩
  · obtain ⟨de, e⟩ := J.inv _ _ dm'
    rw [inv_inv] at de e
    have ha := (L.alg.add _ _ _ (L.pow.defined_add_two hm) de).2
    rw [add_neg_cancel, show P.pow x 0 = 1 from by simpa using L.pow.pow_int x 0, e] at ha
    have q := eq_inv_of_mul_eq_one_right ha.symm
    rw [q, inv_inv, L.pow.pow_add_two _ x0]
    generalize P.pow x m = M
    generalize P.pow (a + b * I.sin (c + d * P.pow x n)) p = Q
    field_simp
  · exact mul_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (zpow_ne_zero _ x0))

theorem rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders_holds_real : rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders.HoldsForAllExponents .real :=
  rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders_holds_of_laws InterpretationLaws.real (InverseAndHalfIntegerPowerLaws.real .none) nonzeroDerivativeMapsAreOpen_real

theorem rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders_holds_complex : rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule059XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionAtAllOrders_holds_of_laws InterpretationLaws.complex (InverseAndHalfIntegerPowerLaws.complex .none) nonzeroDerivativeMapsAreOpen_complex

/-- Substitute the reciprocal at every order for which the source has a value. -/
def rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders : CalculusRule := { rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution with
  id := "integration.rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders"
  conditions := [] }

theorem rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : InverseAndHalfIntegerPowerLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders.conditions rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders.body rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders.result rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders.integrals rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders.substs := by
  refine L.substitution_holds_of_locally_constant_factor hM (zs := []) (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t h0 hz => ?_
  clear hz
  simp only [List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders, rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitution, Toolkit.sumExpression, Toolkit.productExpression, powerExpression, variableExpression, integerExpression] at h0 ⊢
  slope_values [rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders] at h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "p" = p at *
  refine ⟨-1, .of_forall fun x hF => ?_⟩
  obtain ⟨hm, hn, hp⟩ := hF
  have x0 := L.pow.ne_zero _ _ hm
  obtain ⟨dn, en⟩ := J.inv _ _ hn
  have hi := inv_ne_zero x0
  have dm' : P.powDefined x⁻¹ (m + 2) := by
    by_cases h : ∃ k : ℤ, m = k
    · obtain ⟨k, rfl⟩ := h
      convert L.pow.int_defined _ (k + 2) hi using 1
      push_cast
      ring
    · exact J.any _ _ _ (fun k hk => h ⟨-k, by rw [Int.cast_neg]; linear_combination -hk⟩) (J.inv _ _ hm).1
  rw [one_mul, neg_one_mul, en]
  refine ⟨x0, ⟨⟨dn, hp⟩, dm', L.alg.ne_zero _ _ dm'⟩, rfl, ?_, ?_⟩
  · obtain ⟨de, e⟩ := J.inv _ _ dm'
    rw [inv_inv] at de e
    have ha := (L.alg.add _ _ _ (L.pow.defined_add_two hm) de).2
    rw [add_neg_cancel, show P.pow x 0 = 1 from by simpa using L.pow.pow_int x 0, e] at ha
    have q := eq_inv_of_mul_eq_one_right ha.symm
    rw [q, inv_inv, L.pow.pow_add_two _ x0]
    generalize P.pow x m = M
    generalize P.pow (a + b * I.cos (c + d * P.pow x n)) p = Q
    field_simp
  · exact mul_ne_zero one_ne_zero (mul_ne_zero (by norm_num) (zpow_ne_zero _ x0))

theorem rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders_holds_real : rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders.HoldsForAllExponents .real :=
  rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders_holds_of_laws InterpretationLaws.real (InverseAndHalfIntegerPowerLaws.real .none) nonzeroDerivativeMapsAreOpen_real

theorem rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders_holds_complex : rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_12Rule060XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionAtAllOrders_holds_of_laws InterpretationLaws.complex (InverseAndHalfIntegerPowerLaws.complex .none) nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi
