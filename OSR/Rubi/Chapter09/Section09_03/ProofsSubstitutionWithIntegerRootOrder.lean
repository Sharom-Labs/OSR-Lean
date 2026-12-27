module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter09.Section09_03.ProofsRules001To067BySubstitution
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionOpenMap
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Substitution by an affine root or a root of a quotient -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder : CalculusRule := { rubi09_03Rule038FunctionOfLinearPowerSubstitution with
    id := "integration.rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder"
    conditions := [.int (.var "n"), .ne (.var "b") (.int 0)] }

noncomputable def rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.heads : List HeadSemantics := []

theorem rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder_holds_of_laws (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.conditions rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.body rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.result rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.integrals rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.substs := by
  refine L.substitution_holds_of_open_map hM fun env hc => ?_
  simp only [rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder, rubi09_03Rule038FunctionOfLinearPowerSubstitution] at hc ⊢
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
  obtain ⟨y0, d1, -, -, e2, e3⟩ := Section09_03.pow_inv_int_exponent_identities L hn n0 h2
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

theorem rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.heads rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.heads], fun E _ => rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.heads rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.heads], fun E _ => rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

def rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder : CalculusRule := { rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution with
    id := "integration.rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder"
    conditions := [.int (.var "n"), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

noncomputable def rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder.heads : List HeadSemantics := []

theorem rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder_holds_of_laws (L : InterpretationLaws I P) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder.conditions rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder.body rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder.result rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder.integrals rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder.substs := by
  refine L.substitution_holds_of_open_map hM fun env hc => ?_
  simp only [rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder, rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitution] at hc ⊢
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
  obtain ⟨y0, d1, d2, e1, e2, e3⟩ := Section09_03.pow_inv_int_exponent_identities L hn n0 h2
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

theorem rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder.heads rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder.heads], fun E _ => rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder.heads rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder.heads], fun E _ => rubi09_03Rule039FunctionOfPowerOfQuotientOfLinearByLinearSubstitutionWithIntegerRootOrder_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

def rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithIntegerRootOrder : CalculusRule := { rubi09_03Rule067FunctionOfLinearPowerSubstitution with
    id := "integration.rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithIntegerRootOrder"
    conditions := [.int (.var "n"), .ne (.var "b") (.int 0)] }

noncomputable def rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.heads : List HeadSemantics := []

theorem rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithIntegerRootOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.heads rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithIntegerRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.heads], fun E _ => rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder_holds_of_laws (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

theorem rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithIntegerRootOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.heads rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithIntegerRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule067FunctionOfLinearPowerSubstitutionWithIntegerRootOrder.heads], fun E _ => rubi09_03Rule038FunctionOfLinearPowerSubstitutionWithIntegerRootOrder_holds_of_laws (.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex⟩

end

end OSR.Rubi
