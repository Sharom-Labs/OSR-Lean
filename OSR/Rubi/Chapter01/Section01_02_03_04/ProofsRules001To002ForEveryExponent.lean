module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules001To022OfXPowerTimesPowersOfBinomialAndTrinomial
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowerVariable
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.PositivePoints
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.SubstitutionDomain

/-!
# `(f x)^m (e x^n)^q (a + b x^n + c x^(2 n))^p` and `(f x)^m (e x^n)^q (a + c x^(2 n))^p` with `y = x^n` for every exponent

Each of the rules 1.2.3.4 #1 and #2 of Rubi 4.17.3.0 substitutes `y = x^n` and needs an integer `(m + 1)/n`. For `e > 0` their variants hold for every `m`:

* `PositiveVariable`: over ℝ, where `x > 0`, for every `n ≠ 0`. For the first rule and a `p` that is no integer, `a`, `b` or `c` must be positive. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, for every real `n ≠ 0` from -1 to 1.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where every power of `y = x^n` splits. -/
theorem rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution_holds_of_power_variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined (env "f" * v) (env "m") → P.powDefined v (env "n") → P.powDefined (env "e" * P.pow v (env "n")) (env "q") →
      IsPowerVariableAt P (env "f") (env "e") (env "m") (env "n") (env "q") ((env "m" + 1) * (env "n")⁻¹ + -1 * 1) v) :
    SubstitutionHoldsForAllExponents I P "x" (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")) :: .ne (.var "n") (.int 0) :: cs) F' rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.result rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.integrals rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2.2
  simp only [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n2" = n2 at hc hs hF ⊢
  obtain ⟨rfl, n0, -⟩ := hc
  refine ⟨P.pow f m * (n * P.pow e ((m + 1) * n⁻¹ + -1 * 1))⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hn : P.powDefined v n := by simp only [hv]
  have hp : P.powDefined (e * P.pow v n) q := by simp only [hv]
  have h := hs n0 v hv.2 (by simp only [hv]) hn hp
  obtain ⟨k1, k2⟩ := h.shifted
  have k3 := h.split
  have k4 := L.alg.ne_zero _ _ h.coeff
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq_add_int (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  have e1 := h.scale.1
  have hq := (L.alg.mul_int v n 2 hn).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hq
  norm_cast at hq
  simp only [hq] at hv
  simp only [hq]
  simp only [add_assoc q]
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [e1, h.coeff, n0, k4, mul_eq_zero, or_self, not_false_eq_true, or_true, and_self]
  · simp only [hv, k1, n0, not_false_eq_true, or_true, and_self]
  · rw [h.scale.2, k3, k2]
    generalize P.pow e ((m + 1) * n⁻¹ + -1 * 1) = K at *
    field_simp

/-- Over ℝ for `e > 0`, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. For a `p` that is no integer, `a`, `b` or `c` must be positive. -/
def rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution with
  id := rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
    .gt (.var "e") (.int 0),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.or (.gt (.var "b") (.int 0)) (.gt (.var "c") (.int 0))))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.4 #1: every m and n for e > 0 where x is positive" }

/-- The heads `rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For `e > 0`, every real `n ≠ 0` from -1 to 1 and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution with
  id := rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
    .gt (.var "e") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.4 #1: every n from -1 to 1 and every m for e > 0" }

/-- The heads `rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable.heads .real := by
  refine holdsForAllExponentsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable, rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution] at hc h ⊢
    read_rule at hc h
    have hq : ∀ v : ℝ, (0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, env "n" = k) → (PowerExtension.realWithHeads E).pow v (2 * env "n") = (v ^ env "n") ^ 2 := fun v h => by
      have hq := (L.alg.mul_int v (env "n") 2 h).2
      rw [show env "n" * ((2 : ℤ) : ℝ) = 2 * env "n" by push_cast; ring] at hq
      exact_mod_cast hq
    have ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, env "n" = k := h.1.2.1
    simp only [hc.1, hq t ht] at h
    have e0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ (show (PowerExtension.realWithHeads E).powDefined (env "f" * t) (env "m") by simp only [h]))
    obtain ⟨s, hs⟩ := exists_pos_near_of_real_quadratic (a := env "a") (b := env "b") (c := env "c") (p := env "p") hc.2.1 hc.2.2.2.2 h.2.2
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      have g1 : 0 < env "f" * v ∨ env "f" * v ≠ 0 ∧ ∃ k : ℤ, env "m" = k := hc.2.2.1.symm.imp (fun h => mul_pos h h1) fun h => ⟨mul_ne_zero e0 h1.ne', h⟩
      have g2 : 0 < env "e" * v ^ env "n" := mul_pos hc.2.2.2.1 (Real.rpow_pos_of_pos h1 _)
      simp only [hc.1, hq v (.inl h1)]
      exact ⟨⟨g1, .inl h1, .inl g2⟩, ⟨.inl h1, .inl h1⟩, hw⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution_holds_of_power_variable L (cs := [.or (.int (.var "m")) (.gt (.var "f") (.int 0)), .gt (.var "e") (.int 0), .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.or (.gt (.var "b") (.int 0)) (.gt (.var "c") (.int 0))))]) (F' := undefinedOnBranchCutsOf rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw hm _ hp => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerVariableAt_real n0 (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) (by simpa using hw) hc.1 (.inr hc.2.1) hp

theorem rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSmallExponents_holds_real : rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution_holds_of_power_variable L (cs := [.or (.int (.var "m")) (.gt (.var "f") (.int 0)), .gt (.var "e") (.int 0), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hm hn hp => ?_
  read_rule at hc
  exact isPowerVariableAt_real_of_small_exponent n0 (hc.2.2.1.elim le_of_lt fun h => h.ge) (hc.2.2.2.elim le_of_lt fun h => h.ge) hc.1 hc.2.1 hm hn hp

theorem rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSmallExponents.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution_holds_of_power_variable L (cs := [.or (.int (.var "m")) (.gt (.var "f") (.int 0)), .gt (.var "e") (.int 0), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw hm _ hp => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerVariableAt_complex_of_conditions n0 (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) (by simpa using hw) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hp

/-- The values for the counterexample over ℂ: `n = 2`, `n2 = 4`, `m = 0`, `b = 0`, `c = 0`, and 1 for everything else. -/
def rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "n2" then 4 else if v = "m" then 0 else if v = "b" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n = 2`, `n2 = 4`, `m = 0`, `b = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = -1`, and the new integrand contains `(-1)^(1/2)`, which has none. -/
theorem rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · norm_num
    · exact complexWithHeads_zero_lt_one _
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable, rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution]
    read_rule
    simp [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSquareSample]
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k2 := k 2
    have k3 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined (v ^ (2 : ℂ)) 1 := .inr ⟨fun h => hv ((Complex.cpow_eq_zero_iff _ _).1 h).1, 1, by simp⟩
    push_cast at k2
    exact ⟨⟨by simpa using k 0, k2, k3⟩, ⟨k2, by simpa using k 4⟩, .inl (by simp)⟩
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSquareSample] at h
    exact not_powDefined_I_sq h.1

theorem rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable_not_holds_with_principal_values : ¬rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable.HoldsWithPrincipalValuesWithHeads rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine new_integrand_defined_at (x := "x") (E := functionsEqualOne ℂ) h ⟨rfl, rfl, rfl⟩ rfl rfl (by simp [HeadInterpretation.Admits, rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable.heads]) rfl rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSquareSample (by constants_off_cuts [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable, rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSquareSample, rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution]) Complex.I (fun k hk => ?_) ?_ (fun h => ?_)
  · simp only [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · norm_num
    · exact complexWithHeads_zero_lt_one _
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionPositiveVariable, rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitution]
    read_rule
    simp [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSquareSample]
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k2 := k 2
    have k3 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined (v ^ (2 : ℂ)) 1 := .inr ⟨fun h => hv ((Complex.cpow_eq_zero_iff _ _).1 h).1, 1, by simp⟩
    push_cast at k2
    exact ⟨⟨by simpa using k 0, k2, k3⟩, ⟨k2, by simpa using k 4⟩, .inl (by simp)⟩
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_02_03_04Rule001TwoXPowersTimesTrinomialPowerSubstitutionSquareSample] at h
    exact not_powDefined_I_sq h.1

/-- The rule for an integrand that may leave points out, where every power of `y = x^n` splits. -/
theorem rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution_holds_of_power_variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined (env "f" * v) (env "m") → P.powDefined v (env "n") → P.powDefined (env "e" * P.pow v (env "n")) (env "q") →
      IsPowerVariableAt P (env "f") (env "e") (env "m") (env "n") (env "q") ((env "m" + 1) * (env "n")⁻¹ + -1 * 1) v) :
    SubstitutionHoldsForAllExponents I P "x" (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")) :: .ne (.var "n") (.int 0) :: cs) F' rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.result rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.integrals rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2.2
  simp only [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "p" = p, env "n2" = n2 at hc hs hF ⊢
  obtain ⟨rfl, n0, -⟩ := hc
  refine ⟨P.pow f m * (n * P.pow e ((m + 1) * n⁻¹ + -1 * 1))⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hn : P.powDefined v n := by simp only [hv]
  have hp : P.powDefined (e * P.pow v n) q := by simp only [hv]
  have h := hs n0 v hv.2 (by simp only [hv]) hn hp
  obtain ⟨k1, k2⟩ := h.shifted
  have k3 := h.split
  have k4 := L.alg.ne_zero _ _ h.coeff
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq_add_int (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  have e1 := h.scale.1
  have hq := (L.alg.mul_int v n 2 hn).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hq
  norm_cast at hq
  simp only [hq] at hv
  simp only [hq]
  simp only [add_assoc q]
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [e1, h.coeff, n0, k4, mul_eq_zero, or_self, not_false_eq_true, or_true, and_self]
  · simp only [hv, k1, n0, not_false_eq_true, or_true, and_self]
  · rw [h.scale.2, k3, k2]
    generalize P.pow e ((m + 1) * n⁻¹ + -1 * 1) = K at *
    field_simp

/-- Over ℝ for `e > 0`, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. -/
def rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution with
  id := rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
    .gt (.var "e") (.int 0)]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.4 #2: every m and n for e > 0 where x is positive" }

/-- The heads `rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For `e > 0`, every real `n ≠ 0` from -1 to 1 and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution with
  id := rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
    .gt (.var "e") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.4 #2: every n from -1 to 1 and every m for e > 0" }

/-- The heads `rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable.heads .real := by
  refine holdsForAllExponentsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable, rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution] at hc h ⊢
    read_rule at hc h
    have hq : ∀ v : ℝ, (0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, env "n" = k) → (PowerExtension.realWithHeads E).pow v (2 * env "n") = (v ^ env "n") ^ 2 := fun v h => by
      have hq := (L.alg.mul_int v (env "n") 2 h).2
      rw [show env "n" * ((2 : ℤ) : ℝ) = 2 * env "n" by push_cast; ring] at hq
      exact_mod_cast hq
    have ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, env "n" = k := h.1.2.1
    simp only [hc.1, hq t ht] at h
    have e0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ (show (PowerExtension.realWithHeads E).powDefined (env "f" * t) (env "m") by simp only [h]))
    obtain ⟨s, hs⟩ := exists_pos_near_of_real_binomial_of_double_exponent (a := env "a") (c := env "c") (p := env "p") (n := env "n") (t := t) ht h.2.2
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      have g1 : 0 < env "f" * v ∨ env "f" * v ≠ 0 ∧ ∃ k : ℤ, env "m" = k := hc.2.2.1.symm.imp (fun h => mul_pos h h1) fun h => ⟨mul_ne_zero e0 h1.ne', h⟩
      have g2 : 0 < env "e" * v ^ env "n" := mul_pos hc.2.2.2 (Real.rpow_pos_of_pos h1 _)
      simp only [hc.1, hq v (.inl h1)]
      exact ⟨⟨g1, .inl h1, .inl g2⟩, .inl h1, hw⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution_holds_of_power_variable L (cs := [.or (.int (.var "m")) (.gt (.var "f") (.int 0)), .gt (.var "e") (.int 0)]) (F' := undefinedOnBranchCutsOf rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw hm _ hp => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerVariableAt_real n0 (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) (by simpa using hw) hc.1 (.inr hc.2) hp

theorem rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSmallExponents_holds_real : rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution_holds_of_power_variable L (cs := [.or (.int (.var "m")) (.gt (.var "f") (.int 0)), .gt (.var "e") (.int 0), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hm hn hp => ?_
  read_rule at hc
  exact isPowerVariableAt_real_of_small_exponent n0 (hc.2.2.1.elim le_of_lt fun h => h.ge) (hc.2.2.2.elim le_of_lt fun h => h.ge) hc.1 hc.2.1 hm hn hp

theorem rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSmallExponents.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution_holds_of_power_variable L (cs := [.or (.int (.var "m")) (.gt (.var "f") (.int 0)), .gt (.var "e") (.int 0), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw hm _ hp => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerVariableAt_complex_of_conditions n0 (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) (by simpa using hw) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hp

/-- The values for the counterexample over ℂ: `n = 2`, `n2 = 4`, `m = 0`, `c = 0`, and 1 for everything else. -/
def rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "n2" then 4 else if v = "m" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n = 2`, `n2 = 4`, `m = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = -1`, and the new integrand contains `(-1)^(1/2)`, which has none. -/
theorem rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · norm_num
    · exact complexWithHeads_zero_lt_one _
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable, rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution]
    read_rule
    simp [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSquareSample]
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k2 := k 2
    have k3 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined (v ^ (2 : ℂ)) 1 := .inr ⟨fun h => hv ((Complex.cpow_eq_zero_iff _ _).1 h).1, 1, by simp⟩
    push_cast at k2
    exact ⟨⟨by simpa using k 0, k2, k3⟩, by simpa using k 4, .inl (by simp)⟩
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSquareSample] at h
    exact not_powDefined_I_sq h.1

theorem rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable_not_holds_with_principal_values : ¬rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable.HoldsWithPrincipalValuesWithHeads rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine new_integrand_defined_at (x := "x") (E := functionsEqualOne ℂ) h ⟨rfl, rfl, rfl⟩ rfl rfl (by simp [HeadInterpretation.Admits, rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable.heads]) rfl rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSquareSample (by constants_off_cuts [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable, rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSquareSample, rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution]) Complex.I (fun k hk => ?_) ?_ (fun h => ?_)
  · simp only [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · norm_num
    · exact complexWithHeads_zero_lt_one _
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionPositiveVariable, rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitution]
    read_rule
    simp [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSquareSample]
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k2 := k 2
    have k3 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined (v ^ (2 : ℂ)) 1 := .inr ⟨fun h => hv ((Complex.cpow_eq_zero_iff _ _).1 h).1, 1, by simp⟩
    push_cast at k2
    exact ⟨⟨by simpa using k 0, k2, k3⟩, by simpa using k 4, .inl (by simp)⟩
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_02_03_04Rule002TwoXPowersTimesBinomialPowerSubstitutionSquareSample] at h
    exact not_powDefined_I_sq h.1

end OSR.Rubi
