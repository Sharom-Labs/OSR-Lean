module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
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
# `(g x)^m (b x^n)^p (c + d x^n)^q (e + f x^n)^r` with `y = x^n` for every exponent

The rule 1.1.3.6 #1 of Rubi 4.17.3.0 substitutes `y = x^n` and needs an integer `(m + 1)/n`. For `b > 0` its variants hold for every `m`:

* `PositiveVariable`: over ℝ, where `x > 0`, for every `n ≠ 0`. For a `q` that is no integer, `c` or `d` must be positive, and for an `r` that is no integer, `e` or `f`. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, for every real `n ≠ 0` from -1 to 1.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where every power of `y = x^n` splits. -/
theorem rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution_holds_of_power_variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined (env "g" * v) (env "m") → P.powDefined v (env "n") → P.powDefined (env "b" * P.pow v (env "n")) (env "p") →
      IsPowerVariableAt P (env "g") (env "b") (env "m") (env "n") (env "p") ((env "m" + 1) * (env "n")⁻¹ + -1 * 1) v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution.result rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f, env "r" = r at hc hs hF ⊢
  obtain ⟨n0, -⟩ := hc
  refine ⟨P.pow g m * (n * P.pow b ((m + 1) * n⁻¹ + -1 * 1))⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hn : P.powDefined v n := by simp only [hv]
  have hp : P.powDefined (b * P.pow v n) p := by simp only [hv]
  have h := hs n0 v hv.2 (by simp only [hv]) hn hp
  obtain ⟨k1, k2⟩ := h.shifted
  have k3 := h.split
  have k4 := L.alg.ne_zero _ _ h.coeff
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq_add_int (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  have e1 := h.scale.1
  simp only [add_assoc p]
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [e1, h.coeff, n0, k4, mul_eq_zero, or_self, not_false_eq_true, or_true, and_self]
  · simp only [hv, k1, n0, not_false_eq_true, or_true, and_self]
  · rw [h.scale.2, k3, k2]
    generalize P.pow b ((m + 1) * n⁻¹ + -1 * 1) = K at *
    field_simp

/-- Over ℝ for `b > 0`, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. For a `q` that is no integer, `c` or `d` must be positive, and for an `r` that is no integer, `e` or `f`. -/
def rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable : CalculusRule := { rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution with
  id := rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .or (.int (.var "m")) (.gt (.var "g") (.int 0)),
    .gt (.var "b") (.int 0),
    .or (.int (.var "q")) (.or (.gt (.var "c") (.int 0)) (.gt (.var "d") (.int 0))),
    .or (.int (.var "r")) (.or (.gt (.var "e") (.int 0)) (.gt (.var "f") (.int 0)))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.6 #1: every m and n for b > 0 where x is positive" }

/-- The heads `rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For `b > 0`, every real `n ≠ 0` from -1 to 1 and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSmallExponents : CalculusRule := { rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution with
  id := rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .or (.int (.var "m")) (.gt (.var "g") (.int 0)),
    .gt (.var "b") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.6 #1: every n from -1 to 1 and every m for b > 0" }

/-- The heads `rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable_holds_real : rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable.heads .real := by
  refine holdsForAllExponentsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable, rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution] at hc h ⊢
    read_rule at hc h
    have e0 : env "g" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ (show (PowerExtension.realWithHeads E).powDefined (env "g" * t) (env "m") by simp only [h]))
    obtain ⟨s, hs⟩ := exists_pos_near_of_two_real_binomials (c := env "c") (d := env "d") (e := env "e") (f := env "f") (q := env "q") (r := env "r") hc.2.2.2.1 hc.2.2.2.2 h.2.1 h.1.2.2 h.2.2
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      have g1 : 0 < env "g" * v ∨ env "g" * v ≠ 0 ∧ ∃ k : ℤ, env "m" = k := hc.2.1.symm.imp (fun h => mul_pos h h1) fun h => ⟨mul_ne_zero e0 h1.ne', h⟩
      have g2 : 0 < env "b" * v ^ env "n" := mul_pos hc.2.2.1 (Real.rpow_pos_of_pos h1 _)
      exact ⟨⟨⟨g1, .inl h1, .inl g2⟩, .inl h1, hw.1⟩, .inl h1, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution_holds_of_power_variable L (cs := [.or (.int (.var "m")) (.gt (.var "g") (.int 0)), .gt (.var "b") (.int 0), .or (.int (.var "q")) (.or (.gt (.var "c") (.int 0)) (.gt (.var "d") (.int 0))), .or (.int (.var "r")) (.or (.gt (.var "e") (.int 0)) (.gt (.var "f") (.int 0)))]) (F' := undefinedOnBranchCutsOf rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw hm _ hp => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerVariableAt_real n0 (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) (by simpa using hw) hc.1 (.inr hc.2.1) hp

theorem rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSmallExponents_holds_real : rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution_holds_of_power_variable L (cs := [.or (.int (.var "m")) (.gt (.var "g") (.int 0)), .gt (.var "b") (.int 0), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hm hn hp => ?_
  read_rule at hc
  exact isPowerVariableAt_real_of_small_exponent n0 (hc.2.2.1.elim le_of_lt fun h => h.ge) (hc.2.2.2.elim le_of_lt fun h => h.ge) hc.1 hc.2.1 hm hn hp

theorem rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSmallExponents_holds_complex : rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSmallExponents.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution_holds_of_power_variable L (cs := [.or (.int (.var "m")) (.gt (.var "g") (.int 0)), .gt (.var "b") (.int 0), .ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw hm _ hp => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerVariableAt_complex_of_conditions n0 (left_ne_zero_of_mul (L.pow.ne_zero _ _ hm)) (by simpa using hw) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2 hp

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, `d = 0`, `f = 0`, and 1 for everything else. -/
def rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "m" then 0 else if v = "d" then 0 else if v = "f" then 0 else 1

/-- Over ℂ at `n = 2`, `m = 0`, `d = 0`, `f = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = -1`, and the new integrand contains `(-1)^(1/2)`, which has none. -/
theorem rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable.heads .complex := fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · exact complexWithHeads_zero_lt_one _
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable, rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution]
    read_rule
    simp [rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSquareSample]
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k2 := k 2
    have k3 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined (v ^ (2 : ℂ)) 1 := .inr ⟨fun h => hv ((Complex.cpow_eq_zero_iff _ _).1 h).1, 1, by simp⟩
    push_cast at k2
    exact ⟨⟨by simpa using k 0, k2, k3⟩, k2, .inl (by simp)⟩
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSquareSample] at h
    exact not_powDefined_I_sq h.1

theorem rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable_not_holds_with_principal_values : ¬rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable.HoldsWithPrincipalValuesWithHeads rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable.heads .complex := fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine new_integrand_defined_at (x := "x") (E := functionsEqualOne ℂ) h ⟨rfl, rfl, rfl⟩ rfl rfl (by simp [HeadInterpretation.Admits, rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable.heads]) rfl rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSquareSample (by constants_off_cuts [rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable, rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSquareSample, rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution]) Complex.I (fun k hk => ?_) ?_ (fun h => ?_)
  · simp only [rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · exact complexWithHeads_zero_lt_one _
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionPositiveVariable, rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitution]
    read_rule
    simp [rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSquareSample]
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k2 := k 2
    have k3 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined (v ^ (2 : ℂ)) 1 := .inr ⟨fun h => hv ((Complex.cpow_eq_zero_iff _ _).1 h).1, 1, by simp⟩
    push_cast at k2
    exact ⟨⟨by simpa using k 0, k2, k3⟩, k2, .inl (by simp)⟩
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_01_03_06Rule001TwoXPowersTimesTwoBinomialPowersSubstitutionSquareSample] at h
    exact not_powDefined_I_sq h.1

end OSR.Rubi
