module

public import OSR.Rubi.C1.S1_2_3_6.Stated3
public import OSR.Toolkit.InverseSubstitution
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.PolynomialReduction
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.2.3.6: the substitution y = 1/x in a polynomial -/

namespace OSR.Rubi.S1_2_3_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule15_substitution [CharZero 𝕜] (L : Laws I P) (R : PowerReciprocal P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivSubstHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals rule15.substs := by
  refine L.subst_inverse fun env hc t hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero,
    CondF, List.mem_singleton, toInt_ofNat, toInt_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, rfl, -, e0⟩ := hc
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  replace e0 : I.ext.bindDefined ⟨"rubi1", "Expon"⟩ [⟨fun v => I.ext.fn "Pq" [v], fun v => I.ext.fnDefined "Pq" [v]⟩] [] := e0
  simp only [hdf] at e0
  obtain ⟨N, hNe⟩ : ∃ N : ℕ, I.ext.bind ⟨"rubi1", "Expon"⟩ [fun v => I.ext.fn "Pq" [v]] [] = (N : 𝕜) := ⟨_, hX.1 _ _⟩
  simp only [hNe]
  have H1n := L.pow.ne_zero _ _ hF.1.1
  have hi : ∀ s : 𝕜, s ≠ 0 → (P.powDefined s (-1) ∧ P.pow s (-1) = s⁻¹) ∧
      (P.powDefined s (N : 𝕜) ∧ P.pow s (N : 𝕜) = s ^ (N : ℤ)) := fun s hs =>
    ⟨L.int_pow (-1) hs (by push_cast; ring) (by rw [zpow_neg_one]), L.int_pow N hs (by push_cast; ring) rfl⟩
  have hr : ∀ s e : 𝕜, P.powDefined s⁻¹ e → P.powDefined s (-1 * e) ∧ P.pow s (-1 * e) = P.pow s⁻¹ e :=
    fun s e hs => by simpa only [inv_inv, neg_one_mul] using R _ _ hs
  have hr2 : ∀ s : 𝕜, P.powDefined s⁻¹ (2 * n) → P.powDefined s (-2 * n) ∧ P.pow s (-2 * n) = P.pow s⁻¹ (2 * n) :=
    fun s hs => by simpa only [show -1 * (2 * n) = -2 * n by ring] using hr s _ hs
  have h2 : ∀ s : 𝕜, s ≠ 0 → P.powDefined s⁻¹ m → P.powDefined s (m + N + 2) ∧
      P.pow s (m + N + 2) = (P.pow s⁻¹ m)⁻¹ * (s ^ (N : ℤ) * s ^ 2) := fun s hs h =>
    L.shift (v := s) (e := m + N + 2) (r := (P.pow s⁻¹ m)⁻¹ * (s ^ (N : ℤ) * s ^ 2)) (-1) (N + 2) (hr s m h).1 (by ring)
      (by push_cast; ring) (by rw [(hr s m h).2, zpow_add₀ hs, zpow_neg_one, zpow_ofNat])
  have hy : (1 * t⁻¹)⁻¹ = t := by rw [one_mul, inv_inv]
  refine ⟨fun v => 1 * v⁻¹, fun s => s⁻¹, 1 * -(t ^ 2)⁻¹, -1, (hasDerivAt_inv H1n).const_mul 1,
    continuousAt_inv₀ (by simpa using H1n), hy, fun v => rfl, fun v h => L.pow.ne_zero _ _ h.1.1,
    fun s h => ?_, ?_, fun v _ Φ => rfl⟩
  · have hs : s ≠ 0 := by simpa using L.pow.ne_zero _ _ h.1.1
    obtain ⟨i1, i2⟩ := hi s hs
    have r1 := hr s n h.2.1.1
    have r2 := hr2 s h.2.1.2
    have r3 := h2 s hs h.1.1
    have z := zpow_ne_zero (N : ℤ) hs
    simp only [i1, i2, r1, r3, r2, h, hdf, e0, hs, z, L.pow_ne h.1.1, exists_const, not_false_eq_true, true_or, true_and, and_true, mul_eq_zero,
      inv_eq_zero, pow_eq_zero_iff, ne_eq, OfNat.ofNat_ne_zero, or_false, false_and, or_self]
  · have hs : 1 * t⁻¹ ≠ 0 := by simpa using H1n
    obtain ⟨i1, i2⟩ := hi _ hs
    have r1 := hr _ n (hy.symm ▸ hF.2.1.1)
    have r2 := hr2 _ (hy.symm ▸ hF.2.1.2)
    have r3 := h2 _ hs (hy.symm ▸ hF.1.1)
    have z := zpow_ne_zero (N : ℤ) hs
    have zm := L.pow_ne hF.1.1
    rw [hy] at i1 r1 r2 r3
    simp only [i1.2, i2.2, r1.2, r3.2, r2.2]
    generalize (1 * t⁻¹) ^ (N : ℤ) = Z at *
    field_simp

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
    fun E hE => rule15_substitution (Laws.realWith E) (.realWith E)
      (hE Heads.polyQ (by simp [rule15.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule15.heads]) _ rfl)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads, Heads.polyQ, Heads.coefficient, Heads.exponent],
    fun E hE => rule15_substitution (Laws.complexWith E) (.complexWith E)
      (hE Heads.polyQ (by simp [rule15.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule15.heads]) _ rfl)⟩

end OSR.Rubi.S1_2_3_6
