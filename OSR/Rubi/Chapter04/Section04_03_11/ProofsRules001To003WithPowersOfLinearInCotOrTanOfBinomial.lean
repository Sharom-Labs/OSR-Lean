module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_11.StatedRules001To024
public import OSR.Rubi.Chapter04.Section04_05_11.StatedRules001To018
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_conditions_imply_n_is_half_integer (env : String → ℝ) (gs : ∀ g ∈ rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions[0]! ∈ rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution])
  have gp := gs _ (show rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions[1]! ∈ rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution])
  norm_num [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq_some_iff _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

theorem rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_holds_real_integer_exponents : rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions[0]! ∈ rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution])
  have gp := guards _ (show rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions[1]! ∈ rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution])
  norm_num [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, Defined, eval, FieldInterpretation.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.eq_one_of_int_of_inv_int hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substitutedValueAt FieldInterpretation.real env rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.substs "x" "I1" z = z := by
    norm_num [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution,substitutedValueAt,eval,FieldInterpretation.real,unit]
  constructor
  · intro i hi
    simp only [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined FieldInterpretation.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,FieldInterpretation.real,unit]
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.substs "x" "I1" t), Defined .real (Function.update env "x" u) rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, Defined,eval,FieldInterpretation.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.integrals[0]! ∈ rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.integrals by simp [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substitutedValueAt .real env rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.substs "x" "I1" t)) rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.integrals[0]!.2) (substitutedValueAt .real env rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues, Defined,eval,FieldInterpretation.real,unit]
    · change HasDerivAt (fun v => eval .real (assignmentWithSubstitutedIntegralValues .real env ["I1"] rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.substs Φ "x" v) rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.result) (eval .real (Function.update env "x" t) rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.body) t
      simpa [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,unit] using d

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_conditions_imply_n_is_half_integer (env : String → ℝ) (gs : ∀ g ∈ rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions[0]! ∈ rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution])
  have gp := gs _ (show rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions[1]! ∈ rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution])
  norm_num [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq_some_iff _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

theorem rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_holds_real_integer_exponents : rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions[0]! ∈ rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution])
  have gp := guards _ (show rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions[1]! ∈ rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution])
  norm_num [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, Defined, eval, FieldInterpretation.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.eq_one_of_int_of_inv_int hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substitutedValueAt FieldInterpretation.real env rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.substs "x" "I1" z = z := by
    norm_num [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution,substitutedValueAt,eval,FieldInterpretation.real,unit]
  constructor
  · intro i hi
    simp only [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined FieldInterpretation.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,FieldInterpretation.real,unit]
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.substs "x" "I1" t), Defined .real (Function.update env "x" u) rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, Defined,eval,FieldInterpretation.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.integrals[0]! ∈ rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.integrals by simp [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substitutedValueAt .real env rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.substs "x" "I1" t)) rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.integrals[0]!.2) (substitutedValueAt .real env rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues, Defined,eval,FieldInterpretation.real,unit]
    · change HasDerivAt (fun v => eval .real (assignmentWithSubstitutedIntegralValues .real env ["I1"] rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.substs Φ "x" v) rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.result) (eval .real (Function.update env "x" t) rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.body) t
      simpa [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,unit] using d

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_conditions_imply_n_is_half_integer (env : String → ℝ) (gs : ∀ g ∈ rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions[0]! ∈ rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions by simp [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution])
  have gp := gs _ (show rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions[1]! ∈ rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions by simp [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution])
  norm_num [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq_some_iff _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_conditions_imply_n_is_half_integer (env : String → ℝ) (gs : ∀ g ∈ rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions[0]! ∈ rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions by simp [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution])
  have gp := gs _ (show rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions[1]! ∈ rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions by simp [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution])
  norm_num [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq_some_iff _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.11 #3: rewriting as the same integral. -/
theorem rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated.conditions
      rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated.body rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated.result
      rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated_holds_real : rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated_holds_complex : rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy
  _root_.OSR.Rubi.rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_03_11.real_pow_neg (u p : ℝ) (h : PowerExtension.real.powDefined u p) :
    PowerExtension.real.pow u p ≠ 0 ∧ PowerExtension.real.pow u (-p) = (PowerExtension.real.pow u p)⁻¹ ∧
      PowerExtension.real.powDefined u (-p) := by
  change u ^ p ≠ 0 ∧ u ^ (-p) = (u ^ p)⁻¹ ∧ _
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨(Real.rpow_pos_of_pos h p).ne', Real.rpow_neg h.le p, Or.inl h⟩
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
    exact ⟨zpow_ne_zero k h, rfl, Or.inr ⟨h, -k, rfl⟩⟩

theorem Section04_03_11.complex_pow_neg (u p : ℂ) (h : PowerExtension.complex.powDefined u p) :
    PowerExtension.complex.pow u p ≠ 0 ∧ PowerExtension.complex.pow u (-p) = (PowerExtension.complex.pow u p)⁻¹ ∧
      PowerExtension.complex.powDefined u (-p) := by
  have hu := PowerDerivativeLaws.complex.ne_zero _ _ h
  refine ⟨fun h0 => hu ((Complex.cpow_eq_zero_iff _ _).1 h0).1, Complex.cpow_neg _ _, ?_⟩
  exact h.elim Or.inl fun ⟨h1, k, hk⟩ => Or.inr ⟨h1, -k, by rw [hk]; push_cast; rfl⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy
  _root_.OSR.Rubi.rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem Section04_03_11.real_csc_defined_of_cot_defined (z : ℝ) (h : FieldInterpretation.real.fnDefined .cot z) :
    FieldInterpretation.real.fnDefined .csc z := h

theorem Section04_03_11.complex_csc_defined_of_cot_defined (z : ℂ) (h : FieldInterpretation.complex.fnDefined .cot z) :
    FieldInterpretation.complex.fnDefined .csc z := h

theorem Section04_03_11.real_pow_zpow_eq_self_of_mul_eq_one (u p : ℝ) (k : ℤ) (h : PowerExtension.real.powDefined u p) (hp : p * k = 1) :
    PowerExtension.real.pow u p ^ k = u := by
  change (u ^ p) ^ k = u
  rcases h with h | ⟨h, j, rfl⟩
  · rw [← Real.rpow_intCast, ← Real.rpow_mul h.le, hp, Real.rpow_one]
  · rw [Real.rpow_intCast, ← zpow_mul, show j * k = 1 by exact_mod_cast hp, zpow_one]

theorem Section04_03_11.complex_pow_zpow_eq_self_of_mul_eq_one (u p : ℂ) (k : ℤ) (h : PowerExtension.complex.powDefined u p)
  (hp : p * k = 1) :
    PowerExtension.complex.pow u p ^ k = u := by
  change (u ^ p) ^ k = u
  rw [← Complex.cpow_mul_int, hp, Complex.cpow_one]

omit [CharZero 𝕜] in
/-- 4.3.11 #1: rewriting as another integral. -/
theorem rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (pinv : ∀ u p (k : ℤ), P.powDefined u p → p * k = 1 → P.pow u p ^ k = u)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (opn : ∀ c d t,
      (I.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, I.tanDefined (c + d * x)) ∧
        ContinuousAt (fun x => I.tan (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .sec (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .sec (c + d * x)) t) ∧
      (I.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .csc (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .cot (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .cot (c + d * x)) t)) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.body
      rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.result rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.integrals rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.substs := by
  intro env hcs t hF
  simp [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hn, k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have hn0 : n ≠ 0 := hn.elim id (K.ne_zero _ _)
  have hN := (neg _ _ hb1.self_of_nhds).1
  have e1 : n⁻¹ + -1 = ((k - 1 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have e2 := pinv t n k hb1.self_of_nhds (by rw [← hk]; exact mul_inv_cancel₀ hn0)
  have hd := hb2.self_of_nhds
  have ho := (opn c d (P.pow t n)).1 (hd)
  refine ⟨⟨hb1, ⟨hn, e1 ▸ K.defined_intCast_nhds_of_ne_zero hN _⟩, ho.1,
    (continuousAt_const.add (continuousAt_const.mul ho.2.1)).eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)⟩, fun Φ h1 => ⟨hn, ?_⟩⟩
  refine ((h1.comp t (K.hasDerivAt_pow_div hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  rw [e1, K.pow_int, zpow_sub_one₀ hN, e2]
  field_simp

theorem rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_holds_real : rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.HoldsForAllExponents .real :=
  rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03_11.real_pow_zpow_eq_self_of_mul_eq_one Section04_03_11.real_pow_neg Toolkit.real_trig_eventually_defined_and_continuousAt

theorem rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_holds_complex : rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03_11.complex_pow_zpow_eq_self_of_mul_eq_one Section04_03_11.complex_pow_neg
    Toolkit.complex_trig_eventually_defined_and_continuousAt

omit [CharZero 𝕜] in
/-- 4.3.11 #2: rewriting as another integral. -/
theorem rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (pinv : ∀ u p (k : ℤ), P.powDefined u p → p * k = 1 → P.pow u p ^ k = u)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (opn : ∀ c d t,
      (I.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, I.tanDefined (c + d * x)) ∧
        ContinuousAt (fun x => I.tan (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .sec (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .sec (c + d * x)) t) ∧
      (I.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .csc (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .cot (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .cot (c + d * x)) t))
    (cotdf : ∀ z, I.fnDefined .cot z → I.fnDefined .csc z) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.body
      rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.result rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.integrals rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.substs := by
  intro env hcs t hF
  simp [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hn, k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have hn0 : n ≠ 0 := hn.elim id (K.ne_zero _ _)
  have hN := (neg _ _ hb1.self_of_nhds).1
  have e1 : n⁻¹ + -1 = ((k - 1 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have e2 := pinv t n k hb1.self_of_nhds (by rw [← hk]; exact mul_inv_cancel₀ hn0)
  have hd := hb2.self_of_nhds
  have ho := (opn c d (P.pow t n)).2 (cotdf _ hd)
  refine ⟨⟨hb1, ⟨hn, e1 ▸ K.defined_intCast_nhds_of_ne_zero hN _⟩, ho.2.2.1,
    (continuousAt_const.add (continuousAt_const.mul ho.2.2.2)).eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)⟩, fun Φ h1 => ⟨hn, ?_⟩⟩
  refine ((h1.comp t (K.hasDerivAt_pow_div hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  rw [e1, K.pow_int, zpow_sub_one₀ hN, e2]
  field_simp

theorem rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_holds_real : rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.HoldsForAllExponents .real :=
  rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03_11.real_pow_zpow_eq_self_of_mul_eq_one Section04_03_11.real_pow_neg Toolkit.real_trig_eventually_defined_and_continuousAt Section04_03_11.real_csc_defined_of_cot_defined

theorem rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_holds_complex : rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03_11.complex_pow_zpow_eq_self_of_mul_eq_one Section04_03_11.complex_pow_neg
    Toolkit.complex_trig_eventually_defined_and_continuousAt Section04_03_11.complex_csc_defined_of_cot_defined

end

end OSR.Rubi
