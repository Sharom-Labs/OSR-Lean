module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
public import OSR.Toolkit.PowerOfPower
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionOpenMap
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Substitutions by contractive principal powers of an affine map or quotient -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem positive_reciprocal_real {E : HeadInterpretation ℝ} {u n z : ℝ}
    (hn : 1 < n) (hu : (PowerExtension.realWithHeads E).powDefined u n⁻¹) :
    IsPowerOfPowerAt (PowerExtension.realWithHeads E) n⁻¹ z u := by
  apply isPowerOfPowerAt_real
  rcases hu with h | ⟨_, j, hj⟩
  · exact h
  have hp : 0 < n⁻¹ := inv_pos.mpr (by linarith)
  have hq : n⁻¹ < 1 := inv_lt_one_of_one_lt₀ hn
  rw [hj] at hp hq
  have a : (0 : ℤ) < j := by exact_mod_cast hp
  have b : j < (1 : ℤ) := by exact_mod_cast hq
  omega

private theorem positive_reciprocal_complex {E : HeadInterpretation ℂ} {u n z : ℂ}
    (hn : (FieldInterpretation.complex.withHeadInterpretation E).lt 1 n)
    (hu : (PowerExtension.complexWithHeads E).powDefined u n⁻¹) :
    IsPowerOfPowerAt (PowerExtension.complexWithHeads E) n⁻¹ z u := by
  have e : n = (n.re : ℂ) := Complex.ext (by simp) (by simpa using hn.2.1)
  have hn' : 1 < n.re := hn.2.2
  let k := n.re⁻¹
  have hk : n⁻¹ = (k : ℂ) := by conv_lhs => rw [e]; exact (Complex.ofReal_inv _).symm
  have hp : 0 < k := inv_pos.mpr (by linarith)
  have hq : k < 1 := inv_lt_one_of_one_lt₀ hn'
  apply isPowerOfPowerAt_complex hk (by linarith) hq.le
  rcases hu with h | ⟨_, j, hj⟩
  · exact h
  have hj' : k = (j : ℝ) := by exact_mod_cast hk.symm.trans hj
  rw [hj'] at hp hq
  have a : (0 : ℤ) < j := by exact_mod_cast hp
  have b : j < (1 : ℤ) := by exact_mod_cast hq
  omega

private theorem positive_reciprocal_identities (L : InterpretationLaws I P) {u n : 𝕜}
    (n0 : n ≠ 0) (hu : P.powDefined u n⁻¹)
    (h : IsPowerOfPowerAt P n⁻¹ n u ∧ IsPowerOfPowerAt P n⁻¹ (n + -1 * 1) u) :
    P.pow u n⁻¹ ≠ 0 ∧ P.powDefined (P.pow u n⁻¹) (n + -1 * 1) ∧
      P.powDefined (P.pow u n⁻¹) n ∧ P.pow (P.pow u n⁻¹) n = u ∧
      P.pow (P.pow u n⁻¹) (n + -1 * 1) * P.pow u n⁻¹ = u ∧
      P.pow u (n⁻¹ + -1) = P.pow u n⁻¹ * u⁻¹ := by
  have y0 := L.alg.ne_zero _ _ hu
  have u0 := L.pow.ne_zero _ _ hu
  have e := h.1.eq
  rw [inv_mul_cancel₀ n0, L.pow.pow_one] at e
  have hy := L.pow.pow_add_int (P.pow u n⁻¹) n (-1) y0
  have hu' := L.pow.pow_add_int u n⁻¹ (-1) u0
  refine ⟨y0, h.2.defined, h.1.defined, e, ?_, ?_⟩
  · simp only [Int.cast_neg, Int.cast_one, zpow_neg_one] at hy
    rw [mul_one, hy, e, inv_mul_cancel_right₀ y0]
  · simpa using hu'

def rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder : CalculusRule := { rubi09_03Rule038FunctionOfLinearPowerSubstitution with
    id := "integration.rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder"
    legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:34"
    conditions := [.gt (.var "n") (.int 1), .ne (.var "b") (.int 0)] }

noncomputable def rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.heads : List HeadSemantics := []

theorem rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_holds_of_laws (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hP : ∀ {u n}, I.lt 1 n → P.powDefined u n⁻¹ → IsPowerOfPowerAt P n⁻¹ n u ∧ IsPowerOfPowerAt P n⁻¹ (n + -1 * 1) u) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.conditions rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.body rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.result rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.integrals rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.substs := by
  refine L.substitution_holds_of_open_map hM fun env hc => ?_
  simp only [rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder, rubi09_03Rule038FunctionOfLinearPowerSubstitution] at hc ⊢
  read_powers at hc ⊢
  simp only [L.pow.pow_neg_one, one_mul]
  obtain ⟨hn, b0⟩ := hc
  refine ⟨_, fun v => (env "n")⁻¹ * P.pow (env "a" + env "b" * v) ((env "n")⁻¹ + -1) * env "b",
    env "n" * (env "b")⁻¹, fun _ => rfl, fun v ⟨⟨h1, h2⟩, h3⟩ => ?_⟩
  have n0 : env "n" ≠ 0 := by
    rcases h1 with ⟨k, hk, h⟩ | h
    · rw [toInt?_neg_one] at hk
      exact h (by have := Option.some.inj hk; omega)
    · exact L.pow.ne_zero _ _ h
  obtain ⟨y0, d1, -, -, e2, e3⟩ := positive_reciprocal_identities L n0 h2 (hP hn h2)
  have u0 := L.pow.ne_zero _ _ h2
  have k : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") v := by
    simpa using ((hasDerivAt_id' v).const_mul (env "b")).const_add (env "a")
  refine ⟨L.hasDerivAt_pow_comp k (.inr h2), ?_, ⟨n0, h2⟩, ⟨d1, h3⟩, ?_, fun z => ⟨b0, rfl⟩⟩
  · beta_reduce
    rw [e3]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero n0) (mul_ne_zero y0 (inv_ne_zero u0))) b0
  · beta_reduce
    rw [e3]
    generalize P.pow (P.pow _ _) (env "n" + -1 * 1) = W at *
    generalize P.pow _ (env "n")⁻¹ = Y at *
    generalize I.ext.fn "f" _ = f0
    field_simp
    linear_combination -f0 * e2

theorem rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.heads rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.heads], fun E _ => rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real (fun h hD => ⟨positive_reciprocal_real h hD, positive_reciprocal_real h hD⟩)⟩

theorem rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.heads rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.heads], fun E _ => rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (fun h hD => ⟨positive_reciprocal_complex h hD, positive_reciprocal_complex h hD⟩)⟩

def rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder : CalculusRule := { rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution with
    id := "integration.rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder"
    legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:35"
    conditions := [.gt (.var "n") (.int 1), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

noncomputable def rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.heads : List HeadSemantics := []

theorem rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder_holds_of_laws (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜)
    (hP : ∀ {u n}, I.lt 1 n → P.powDefined u n⁻¹ → IsPowerOfPowerAt P n⁻¹ n u ∧ IsPowerOfPowerAt P n⁻¹ (n + -1 * 1) u) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.conditions rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.body rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.result rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.integrals rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.substs := by
  refine L.substitution_holds_of_open_map hM fun env hc => ?_
  simp only [rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder, rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution] at hc ⊢
  read_powers at hc ⊢
  simp only [L.pow.pow_neg_one, one_mul, toInt?_neg_one]
  obtain ⟨hn, b0⟩ := hc
  refine ⟨_, fun v => (env "n")⁻¹ * P.pow ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹) ((env "n")⁻¹ + -1) *
      ((env "b" * env "c" + -1 * (env "a" * env "d")) * ((env "c" + env "d" * v) ^ 2)⁻¹),
    env "n" * (env "b" * env "c" + -1 * (env "a" * env "d")), fun _ => rfl, fun v ⟨⟨h0, h1, h2⟩, h3⟩ => ?_⟩
  have ne : ∀ w : 𝕜, ((∃ n, some (-1 : ℤ) = some n ∧ (n < 0 → ¬w = 0)) ∨ P.powDefined w (-1)) → w ≠ 0 := by
    rintro w (⟨k, hk, h⟩ | h)
    · exact h (by have := Option.some.inj hk; omega)
    · exact L.pow.ne_zero _ _ h
  have n0 := ne _ h1
  have w0 := ne _ h0
  obtain ⟨y0, d1, d2, e1, e2, e3⟩ := positive_reciprocal_identities L n0 h2 (hP hn h2)
  have u0 := L.pow.ne_zero _ _ h2
  have k1 : HasDerivAt (fun v => env "a" + env "b" * v) (env "b") v := by
    simpa using ((hasDerivAt_id' v).const_mul (env "b")).const_add (env "a")
  have k2 : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") v := by
    simpa using ((hasDerivAt_id' v).const_mul (env "d")).const_add (env "c")
  have k : HasDerivAt (fun v => (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹)
      ((env "b" * env "c" + -1 * (env "a" * env "d")) * ((env "c" + env "d" * v) ^ 2)⁻¹) v :=
    (k1.fun_mul (k2.fun_inv w0)).congr_deriv (by field_simp; ring)
  have q0 : env "b" + -1 * (env "d" * ((env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹)) =
      (env "b" * env "c" + -1 * (env "a" * env "d")) * (env "c" + env "d" * v)⁻¹ := by
    field_simp
    ring
  have q1 := mul_ne_zero b0 (inv_ne_zero w0)
  refine ⟨L.hasDerivAt_pow_comp k (.inr h2), ?_, ⟨w0, n0, h2⟩, ⟨⟨d1, h3⟩, d2, ?_⟩, ?_, fun z => rfl⟩
  · beta_reduce
    rw [e3]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero n0) (mul_ne_zero y0 (inv_ne_zero u0)))
      (mul_ne_zero b0 (inv_ne_zero (pow_ne_zero 2 w0)))
  · rw [e1, q0]
    exact pow_ne_zero 2 q1
  · beta_reduce
    rw [e1, q0, e3]
    generalize P.pow (P.pow _ _) (env "n" + -1 * 1) = W at *
    generalize P.pow _ (env "n")⁻¹ = Y at *
    generalize I.ext.fn "f" _ = f0
    generalize (env "a" + env "b" * v) * (env "c" + env "d" * v)⁻¹ = q at *
    generalize env "b" * env "c" + -1 * (env "a" * env "d") = D at *
    field_simp
    linear_combination -f0 * e2

theorem rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.heads rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.heads], fun E _ => rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real (fun h hD => ⟨positive_reciprocal_real h hD, positive_reciprocal_real h hD⟩)⟩

theorem rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.heads rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.heads], fun E _ => rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (fun h hD => ⟨positive_reciprocal_complex h hD, positive_reciprocal_complex h hD⟩)⟩

def rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder : CalculusRule := { rubi09_03Rule067FunctionOfLinearPowerSubstitution with
    id := "integration.rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder"
    legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:62"
    conditions := [.gt (.var "n") (.int 1), .ne (.var "b") (.int 0)] }

noncomputable def rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.heads : List HeadSemantics := []

theorem rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.heads rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.heads], fun E _ => rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real (fun h hD => ⟨positive_reciprocal_real h hD, positive_reciprocal_real h hD⟩)⟩

theorem rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.heads rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.heads], fun E _ => rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex (fun h hD => ⟨positive_reciprocal_complex h hD, positive_reciprocal_complex h hD⟩)⟩

theorem rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "n" then 3/2 else if k = "a" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.body := by
  norm_num [rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder, rubi09_03Rule038FunctionOfLinearPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, Complex.cpow_neg_one, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

theorem rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "n" then 3/2 else if k = "a" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.body := by
  norm_num [rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder, rubi09_03Rule038FunctionOfLinearPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    PowerExtension.complex, Function.update, Complex.cpow_neg_one, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

theorem rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "n" then 3/2 else if k = "a" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.body := by
  norm_num [rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder, rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, Complex.cpow_neg_one, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

theorem rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "n" then 3/2 else if k = "a" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder.body := by
  norm_num [rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithPositiveReciprocalOrder, rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    PowerExtension.complex, Function.update, Complex.cpow_neg_one, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

theorem rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "n" then 3/2 else if k = "a" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.body := by
  norm_num [rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder, rubi09_03Rule067FunctionOfLinearPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, Complex.cpow_neg_one, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

theorem rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "n" then 3/2 else if k = "a" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder.body := by
  norm_num [rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithPositiveReciprocalOrder, rubi09_03Rule067FunctionOfLinearPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    PowerExtension.complex, Function.update, Complex.cpow_neg_one, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

end

end OSR.Rubi
