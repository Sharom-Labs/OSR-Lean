module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_01.StatedRules001To036
public import OSR.Toolkit.ReciprocalQuadratic
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.SubstitutionDomain
import OSR.Rubi.Chapter05.Section05_05_01.ProofsRules001To020ByReduction -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.InverseSecantSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: substitution by `1/x` -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (_ : PowersOfReciprocalsLaw P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.conditions rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.body rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.result rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.integrals rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution] at hc ⊢
  read_rule at hc ⊢
  have hp := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => (-1 : 𝕜), fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := hk ▸ L.pow.int_defined _ _ E0
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k * (t ^ k) ^ 2 := by
    rw [hk, L.pow.pow_int, eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm k]
  have pE : P.pow (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k := by rw [hk, L.pow.pow_int]
  have hT := zpow_two_mul_add_two t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 2 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have d3 : P.powDefined t⁻¹ (2 * (env "p" + 1)) := he ▸ L.pow.int_defined _ _ (inv_ne_zero t0)
  have e3 : P.pow t⁻¹ (2 * (env "p" + 1)) = (t ^ (2 * k + 2))⁻¹ := by rw [he, L.pow.pow_int, inv_zpow]
  rw [hT] at e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ k ≠ 0 := zpow_ne_zero _ t0
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ k = X
    generalize t ^ k = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)⁻¹) (env "n") = V
    field_simp
  | assumption
  | tauto
  | skip

theorem rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads], fun E _ => rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads], fun E _ => rubi05_05_01Rule017QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (_ : PowersOfReciprocalsLaw P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.conditions rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.body rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.result rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.integrals rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution] at hc ⊢
  read_rule at hc ⊢
  have hp := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => (-1 : 𝕜), fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := hk ▸ L.pow.int_defined _ _ E0
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k * (t ^ k) ^ 2 := by
    rw [hk, L.pow.pow_int, eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm k]
  have pE : P.pow (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k := by rw [hk, L.pow.pow_int]
  have hT := zpow_two_mul_add_two t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 2 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have d3 : P.powDefined t⁻¹ (2 * (env "p" + 1)) := he ▸ L.pow.int_defined _ _ (inv_ne_zero t0)
  have e3 : P.pow t⁻¹ (2 * (env "p" + 1)) = (t ^ (2 * k + 2))⁻¹ := by rw [he, L.pow.pow_int, inv_zpow]
  rw [hT] at e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ k ≠ 0 := zpow_ne_zero _ t0
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ k = X
    generalize t ^ k = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)⁻¹) (env "n") = V
    field_simp
  | assumption
  | tauto
  | skip

theorem rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads], fun E _ => rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads], fun E _ => rubi05_05_01Rule018QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (R : PowersOfReciprocalsLaw P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.conditions rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.body rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.result rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.integrals rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution] at hc ⊢
  read_rule at hc ⊢
  have hp := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => (-1 : 𝕜), fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := hk ▸ L.pow.int_defined _ _ E0
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k * (t ^ k) ^ 2 := by
    rw [hk, L.pow.pow_int, eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm k]
  have pE : P.pow (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k := by rw [hk, L.pow.pow_int]
  have hT := zpow_two_mul_add_two t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 2 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have dm : P.powDefined t (env "m") := by tauto
  have M0' := L.alg.ne_zero _ _ dm
  have d1 := L.pow.shift_defined t (env "m") (2 * k + 2) dm
  have e1 := L.pow.pow_add_int t (env "m") (2 * k + 2) t0
  obtain ⟨d2, e2⟩ := L.pow_neg_eq_inv_pow d1 rfl
  obtain ⟨d3, e3⟩ := R _ _ d2
  rw [e2, e1, hT] at e3
  rw [neg_neg, ← he] at d3 e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ k ≠ 0 := zpow_ne_zero _ t0
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ k = X
    generalize t ^ k = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)⁻¹) (env "n") = V
    generalize P.pow t (env "m") = M at *
    have M0 : M ≠ 0 := M0'
    field_simp
  | assumption
  | tauto
  | skip

theorem rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads], fun E _ => rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads], fun E _ => rubi05_05_01Rule027XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (R : PowersOfReciprocalsLaw P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.conditions rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.body rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.result rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.integrals rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution] at hc ⊢
  read_rule at hc ⊢
  have hp := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => (-1 : 𝕜), fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := hk ▸ L.pow.int_defined _ _ E0
  have pU : P.pow (env "d" + env "e" * t ^ 2) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k * (t ^ k) ^ 2 := by
    rw [hk, L.pow.pow_int, eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm k]
  have pE : P.pow (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") = (env "e" + env "d" * (t ^ 2)⁻¹) ^ k := by rw [hk, L.pow.pow_int]
  have hT := zpow_two_mul_add_two t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 2 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have dm : P.powDefined t (env "m") := by tauto
  have M0' := L.alg.ne_zero _ _ dm
  have d1 := L.pow.shift_defined t (env "m") (2 * k + 2) dm
  have e1 := L.pow.pow_add_int t (env "m") (2 * k + 2) t0
  obtain ⟨d2, e2⟩ := L.pow_neg_eq_inv_pow d1 rfl
  obtain ⟨d3, e3⟩ := R _ _ d2
  rw [e2, e1, hT] at e3
  rw [neg_neg, ← he] at d3 e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3]
    have T0 : t ^ k ≠ 0 := zpow_ne_zero _ t0
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ k = X
    generalize t ^ k = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)⁻¹) (env "n") = V
    generalize P.pow t (env "m") = M at *
    have M0 : M ≠ 0 := M0'
    field_simp
  | assumption
  | tauto
  | skip

theorem rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads], fun E _ => rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads], fun E _ => rubi05_05_01Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

noncomputable def rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (_ : PowersOfReciprocalsLaw P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (rr : RootReciprocal I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.conditions rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.body rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.result rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.integrals rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨-, -, -, hp, he0, hd0, -⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (v ^ 2) 2 * v⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : SquareRootDefinedAndNonzero I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  obtain ⟨rS, rE, hR⟩ := rr _ _ _ he0 hd0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have d3 : P.powDefined t⁻¹ (2 * (env "p" + 1)) := he ▸ L.pow.int_defined _ _ (inv_ne_zero t0)
  have e3 : P.pow t⁻¹ (2 * (env "p" + 1)) = (t ^ (2 * k + 1))⁻¹ := by rw [he, L.pow.pow_int, inv_zpow]
  rw [hT] at e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q3 := rS.1
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.hasDerivAt_root_sq_div_self_eq_zero t0 rS.1, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3, hR]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)⁻¹) (env "n") = V
    field_simp
  | assumption
  | tauto
  | skip

theorem rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads], fun E _ => rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real (.real E)⟩

theorem rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads], fun E _ => rubi05_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (.complex E)⟩

noncomputable def rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (_ : PowersOfReciprocalsLaw P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (rr : RootReciprocal I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.conditions rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.body rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.result rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.integrals rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨-, -, -, hp, he0, hd0, -⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (v ^ 2) 2 * v⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : SquareRootDefinedAndNonzero I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  obtain ⟨rS, rE, hR⟩ := rr _ _ _ he0 hd0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have d3 : P.powDefined t⁻¹ (2 * (env "p" + 1)) := he ▸ L.pow.int_defined _ _ (inv_ne_zero t0)
  have e3 : P.pow t⁻¹ (2 * (env "p" + 1)) = (t ^ (2 * k + 1))⁻¹ := by rw [he, L.pow.pow_int, inv_zpow]
  rw [hT] at e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q3 := rS.1
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.hasDerivAt_root_sq_div_self_eq_zero t0 rS.1, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3, hR]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)⁻¹) (env "n") = V
    field_simp
  | assumption
  | tauto
  | skip

theorem rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_real_with_heads : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads], fun E _ => rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real (.real E)⟩

theorem rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads], fun E _ => rubi05_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (.complex E)⟩

noncomputable def rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (R : PowersOfReciprocalsLaw P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (rr : RootReciprocal I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.conditions rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.body rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.result rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.integrals rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hp, he0, hd0⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (v ^ 2) 2 * v⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccos (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : SquareRootDefinedAndNonzero I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  obtain ⟨rS, rE, hR⟩ := rr _ _ _ he0 hd0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have dm : P.powDefined t (env "m") := by tauto
  have M0' := L.alg.ne_zero _ _ dm
  have d1 := L.pow.shift_defined t (env "m") (2 * k + 1) dm
  have e1 := L.pow.pow_add_int t (env "m") (2 * k + 1) t0
  obtain ⟨d2, e2⟩ := L.pow_neg_eq_inv_pow d1 rfl
  obtain ⟨d3, e3⟩ := R _ _ d2
  rw [e2, e1, hT] at e3
  rw [neg_neg, ← he] at d3 e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q3 := rS.1
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.hasDerivAt_root_sq_div_self_eq_zero t0 rS.1, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3, hR]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)⁻¹) (env "n") = V
    generalize P.pow t (env "m") = M at *
    have M0 : M ≠ 0 := M0'
    field_simp
  | assumption
  | tauto
  | skip

theorem rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads], fun E _ => rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real (.real E)⟩

theorem rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution.heads], fun E _ => rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (.complex E)⟩

noncomputable def rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads : List HeadSemantics := []

theorem rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (R : PowersOfReciprocalsLaw P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) (rr : RootReciprocal I) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.conditions rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.body rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.result rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.integrals rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hp, he0, hd0⟩ := hc
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun v => -1 * I.root (v ^ 2) 2 * v⁻¹, fun _ => by ring, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arcsin (env "c" * t)⁻¹ := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
  have t2 : ¬t ^ 2 = 0 := pow_ne_zero 2 t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have eU : (env "d" + env "e" * t ^ 2) = (env "e" + env "d" * (t ^ 2)⁻¹) * t ^ 2 := by field_simp; ring
  have eE : env "e" + env "d" * t⁻¹ ^ 2 = (env "e" + env "d" * (t ^ 2)⁻¹) := by rw [inv_pow]
  have U0 := L.pow.ne_zero _ _ hU
  have E0 : (env "e" + env "d" * (t ^ 2)⁻¹) ≠ 0 := left_ne_zero_of_mul (eU ▸ U0)
  obtain ⟨k, hk⟩ := hp
  have rU : SquareRootDefinedAndNonzero I (env "d" + env "e" * t ^ 2) := ⟨L.root_of_half _ _ k hU (by linear_combination hk), U0⟩
  obtain ⟨rS, rE, hR⟩ := rr _ _ _ he0 hd0 rU
  have hj : env "p" = ((k - 1 : ℤ) : 𝕜) + 2⁻¹ := by
    have h2 : (2⁻¹ : 𝕜) + 2⁻¹ = 1 := by norm_num
    push_cast
    linear_combination hk - h2
  have dE : P.powDefined (env "e" + env "d" * (t ^ 2)⁻¹) (env "p") := L.root_pow _ _ rE.1 rE.2
  obtain ⟨-, -, pU⟩ := L.pow_int_half hj rU
  obtain ⟨-, r0, pE⟩ := L.pow_int_half hj rE
  have eU2 : (env "d" + env "e" * t ^ 2) ^ (k - 1) = (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) * (t ^ (k - 1)) ^ 2 := by
    rw [eU, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (k - 1)]
  rw [eU2] at pU
  have hT := zpow_odd_cube t0 k
  have he : 2 * (env "p" + 1) = ((2 * k + 1 : ℤ) : 𝕜) := by
    push_cast
    have h2 : (2 : 𝕜) * 2⁻¹ = 1 := by norm_num
    linear_combination 2 * hk - h2
  have dm : P.powDefined t (env "m") := by tauto
  have M0' := L.alg.ne_zero _ _ dm
  have d1 := L.pow.shift_defined t (env "m") (2 * k + 1) dm
  have e1 := L.pow.pow_add_int t (env "m") (2 * k + 1) t0
  obtain ⟨d2, e2⟩ := L.pow_neg_eq_inv_pow d1 rfl
  obtain ⟨d3, e3⟩ := R _ _ d2
  rw [e2, e1, hT] at e3
  rw [neg_neg, ← he] at d3 e3
  have y0 := L.alg.ne_zero _ _ d3
  simp only [hz, eE]
  have q1 := rE.1
  have q2 := rU.1
  have q3 := rS.1
  refine ⟨(hasDerivAt_inv t0), neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), L.hasDerivAt_root_sq_div_self_eq_zero t0 rS.1, ?_⟩
  repeat' apply And.intro
  all_goals first
  | rw [pU, pE, e3, hR]
    have T0 : t ^ (k - 1) ≠ 0 := zpow_ne_zero _ t0
    generalize I.root (env "e" + env "d" * (t ^ 2)⁻¹) 2 = r at *
    generalize (env "e" + env "d" * (t ^ 2)⁻¹) ^ (k - 1) = X
    generalize t ^ (k - 1) = T at *
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)⁻¹) (env "n") = V
    generalize P.pow t (env "m") = M at *
    have M0 : M ≠ 0 := M0'
    field_simp
  | assumption
  | tauto
  | skip

theorem rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads], fun E _ => rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real (.real E)⟩

theorem rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution.heads], fun E _ => rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution_holds_of_laws (.complexWithHeads E) (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (.complex E)⟩

end

end OSR.Rubi
