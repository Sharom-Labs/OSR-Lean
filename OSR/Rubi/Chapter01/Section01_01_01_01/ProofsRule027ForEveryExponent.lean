module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowerVariable
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.SubstitutionDomain

/-!
# `x^m (a x^n)^p` with `y = x^n` for every exponent

The rule 1.1.1.1 #27 of Rubi 4.17.3.0 needs an integer `(m + 1)/n`. Its variants do not, but need `a > 0` instead:

* `PositiveVariable`: over ℝ, where `x > 0`, for every `n` and `m` with `n ≠ 0`. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, if the exponent of `y` is real and from -1 to 1.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where `(a x^n)^p x^m = a^(-r) (a x^n)^(p + r) x^(n - 1)` with `r = (m + 1)/n - 1`. -/
theorem rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_of_power_variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_01_01Rule027TwoXPowersSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_01_01Rule027TwoXPowersSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m") → P.powDefined v (env "n") →
      P.powDefined (env "a" * P.pow v (env "n")) (env "p") → IsPowerVariableAt P 1 (env "a") (env "m") (env "n") (env "p") ((env "m" + 1) * (env "n")⁻¹ + -1 * 1) v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi01_01_01_01Rule027TwoXPowersSubstitution.result rubi01_01_01_01Rule027TwoXPowersSubstitution.integrals rubi01_01_01_01Rule027TwoXPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi01_01_01_01Rule027TwoXPowersSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "n" = n, env "p" = p at hc hs hF ⊢
  obtain ⟨n0, -⟩ := hc
  refine ⟨(n * P.pow a ((m + 1) * n⁻¹ + -1 * 1))⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have hp : P.powDefined (a * P.pow v n) p := by simp only [hv]
  have h := hs n0 v hv.2 hm hn hp
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq_add_int (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  have k0 := L.alg.ne_zero _ _ h.coeff
  have k1 := h.coeff
  have e1 : (m + 1) * n⁻¹ + p + -1 * 1 = p + ((m + 1) * n⁻¹ + -1 * 1) := by ring
  have k2 := h.shifted
  rw [← e1] at k2
  have k3 := h.split
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [n0, k0, k1, one_mul, mul_eq_zero, or_self, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [k2, n0, not_false_eq_true, or_true, and_self]
  · rw [k3, k2.2]
    generalize P.pow a ((m + 1) * n⁻¹ + -1 * 1) = A at k0 ⊢
    generalize P.pow (P.pow v n) ((m + 1) * n⁻¹ + -1 * 1) = B
    field_simp

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. If `(m + 1)/n` or `p` is no integer, `a` must be positive. -/
def rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable : CalculusRule := { rubi01_01_01_01Rule027TwoXPowersSubstitution with
  id := rubi01_01_01_01Rule027TwoXPowersSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .or (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.1.1 #27: every m and n where x is positive" }

/-- The heads `rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. `a` must be positive. -/
def rubi01_01_01_01Rule027TwoXPowersSubstitutionSmallExponents : CalculusRule := { rubi01_01_01_01Rule027TwoXPowersSubstitution with
  id := rubi01_01_01_01Rule027TwoXPowersSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .gt (.var "a") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.1.1 #27: every n from -1 to 1 except 0 and every m" }

/-- The heads `rubi01_01_01_01Rule027TwoXPowersSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_01_01_01Rule027TwoXPowersSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable_holds_real : rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable.heads .real := by
  refine holdsForAllExponentsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable, rubi01_01_01_01Rule027TwoXPowersSubstitution] at hc h ⊢
    read_rule at hc h
    have a0 : env "a" ≠ 0 := left_ne_zero_of_mul (h.2.2.elim (fun h => h.ne') fun h => h.1)
    obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ᶠ v in 𝓝 s, 0 < v ∧ (0 < env "a" * v ^ env "n" ∨ env "a" * v ^ env "n" ≠ 0 ∧ ∃ k : ℤ, env "p" = k) :=
      ⟨1, (lt_mem_nhds one_pos).mono fun v hv => ⟨hv, hc.2.2.symm.imp (fun h => mul_pos h (Real.rpow_pos_of_pos hv _)) fun h => ⟨mul_ne_zero a0 (Real.rpow_pos_of_pos hv _).ne', h⟩⟩⟩
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h1, hw⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_of_power_variable L (cs := [.or (.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))) (.gt (.var "a") (.int 0)), .or (.int (.var "p")) (.gt (.var "a") (.int 0))]) (F' := undefinedOnBranchCutsOf rubi01_01_01_01Rule027TwoXPowersSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw hm hn hp => (by read_rule at hc; exact isPowerVariableAt_real n0 one_ne_zero (by simpa using hw) (.inr one_pos) (hc.1.imp (fun ⟨_, k, h⟩ => ⟨k - 1, by rw [h]; push_cast; ring⟩) id) hp)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi01_01_01_01Rule027TwoXPowersSubstitutionSmallExponents_holds_real : rubi01_01_01_01Rule027TwoXPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule027TwoXPowersSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule027TwoXPowersSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_of_power_variable L (cs := [.gt (.var "a") (.int 0), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hm hn hs => ?_
  read_rule at hc
  exact isPowerVariableAt_real_of_small_exponent n0 (hc.2.1.elim le_of_lt fun h => h.ge) (hc.2.2.elim le_of_lt fun h => h.ge) (.inr one_pos) hc.1 (by simpa using hm) hn hs

theorem rubi01_01_01_01Rule027TwoXPowersSubstitutionSmallExponents_holds_complex : rubi01_01_01_01Rule027TwoXPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule027TwoXPowersSubstitutionSmallExponents.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule027TwoXPowersSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_of_power_variable L (cs := [.gt (.var "a") (.int 0), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi01_01_01_01Rule027TwoXPowersSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ hs => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerVariableAt_complex_of_conditions n0 one_ne_zero (by simpa using hw) (.inr ⟨by simp, by simp, by simp⟩) hc.1 hc.2.1 hc.2.2 hs

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, and 1 for everything else. -/
def rubi01_01_01_01Rule027TwoXPowersSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "m" then 0 else 1

/-- Over ℂ at `n = 2`, `m = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(1/2)`, which has none. -/
theorem rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable.heads .complex := fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_01_01_01Rule027TwoXPowersSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num [rubi01_01_01_01Rule027TwoXPowersSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    exact .inr ⟨by simp, by simp, by simp⟩
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable, rubi01_01_01_01Rule027TwoXPowersSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    have k6 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined u 1 := fun u hu => .inr ⟨hu, 1, by simp⟩
    have k7 := k6 _ (L.alg.ne_zero _ _ k1)
    have k8 := k6 _ (L.alg.ne_zero _ _ k2)
    simp [rubi01_01_01_01Rule027TwoXPowersSubstitutionSquareSample, k0, k1, k2, k4, k5, k7, k8]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_01_01_01Rule027TwoXPowersSubstitutionSquareSample] at h
    exact not_powDefined_I_sq h

theorem rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable_not_holds_with_principal_values : ¬rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable.HoldsWithPrincipalValuesWithHeads rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable.heads .complex := fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine new_integrand_defined_at (x := "x") (E := functionsEqualOne ℂ) h ⟨rfl, rfl, rfl⟩ rfl rfl (by simp [HeadInterpretation.Admits, rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable.heads]) rfl rubi01_01_01_01Rule027TwoXPowersSubstitutionSquareSample (by constants_off_cuts [rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable, rubi01_01_01_01Rule027TwoXPowersSubstitutionSquareSample, rubi01_01_01_01Rule027TwoXPowersSubstitution]) Complex.I (fun k hk => ?_) ?_ (fun h => ?_)
  · simp only [rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num [rubi01_01_01_01Rule027TwoXPowersSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    exact .inr ⟨by simp, by simp, by simp⟩
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_01_01Rule027TwoXPowersSubstitutionPositiveVariable, rubi01_01_01_01Rule027TwoXPowersSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    have k6 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined u 1 := fun u hu => .inr ⟨hu, 1, by simp⟩
    have k7 := k6 _ (L.alg.ne_zero _ _ k1)
    have k8 := k6 _ (L.alg.ne_zero _ _ k2)
    simp [rubi01_01_01_01Rule027TwoXPowersSubstitutionSquareSample, k0, k1, k2, k4, k5, k7, k8]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_01_01_01Rule027TwoXPowersSubstitutionSquareSample] at h
    exact not_powDefined_I_sq h

end OSR.Rubi
