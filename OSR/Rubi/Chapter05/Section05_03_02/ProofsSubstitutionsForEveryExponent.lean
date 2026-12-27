module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules005To024
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowerOfPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.PositivePointsOfInverseFunctions
import OSR.Toolkit.PowerVariable
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.SubstitutionDomain

/-!
# `x^m (a + b arctan(c x^n))^p`, and with `arccot`, with `y = x^n` for every exponent

The rules 5.3.2 #9 and #10 of Rubi 4.17.3.0 need an integer `(m + 1)/n`. Their variants do not:

* `PositiveVariable`: over ℝ, where `x > 0`, for every `m` and every `n ≠ 0`. If `p` is no integer, a condition says that the base is positive somewhere for `x > 0`. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, if the exponent of `y` is real and from -1 to 1. Nothing is asked of the other parameters.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v ((env "n") * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.result rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.integrals rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hs hF ⊢
  obtain ⟨n0, -⟩ := hc
  refine ⟨n⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have hK := hn
  have hS : P.powDefined v (n * ((m + 1) * n⁻¹ + -1 * 1)) := by
    have h1 := (L.alg.mul_int v n (-1) hn).1
    rw [show n * ((m + 1) * n⁻¹ + -1 * 1) = m + n * ((-1 : ℤ) : 𝕜) + 1 by push_cast; field_simp; ring]
    exact L.pow.defined_of_eq_add_int 1 (L.alg.add _ _ _ hm h1).1 (by push_cast; ring)
  have h := hs n0 v hv.2 hK _ hS
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq_add_int (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  have k3 : P.pow v m = P.pow (P.pow v n) ((m + 1) * n⁻¹ + -1 * 1) * P.pow v (n - 1) := by
    rw [h.eq, ← (L.alg.add _ _ _ h.base w1).2]; congr 1; field_simp; ring
  have k1 := h.defined
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [hv, k1, n0, not_false_eq_true, or_true, and_self]
  · rw [k3]
    field_simp

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. For a `p` that is no integer, `a ≥ 0` and `a > 0` or `b c > 0`. -/
def rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionPositiveVariable : CalculusRule := { rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution with
  id := rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .or (.int (.var "p")) (.ge (.var "a") (.int 0)),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.app2 .mul (.var "b") (.var "c")) (.int 0)))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 5.3.2 #9: every m and n where x is positive" }

/-- The heads `rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSmallExponents : CalculusRule := { rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution with
  id := rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 5.3.2 #9: every n from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionPositiveVariable_holds_real : rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionPositiveVariable, rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_arctan (a := env "a") (b := env "b") (c := env "c") (n := env "n") (p := env "p") (t := t) (hc.2.1.imp id fun h => h.elim le_of_lt fun h => h.ge) hc.2.2 h.2.2
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, ⟨.inl h1, trivial⟩, hw⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "p")) (.ge (.var "a") (.int 0)), .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.app2 .mul (.var "b") (.var "c")) (.int 0)))]) (F' := undefinedOnBranchCutsOf rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSmallExponents_holds_real : rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSmallExponents_holds_complex : rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, `b = 0`, `c = 0`, and 1 for everything else. -/
def rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "m" then 0 else if v = "b" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n = 2`, `m = 0`, `b = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num [rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionPositiveVariable, rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    have k6 : (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).arctanDefined 0 := show 1 + (0 : ℂ) ^ 2 ∈ Complex.slitPlane by simp
    simp [rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSquareSample, k0, k1, k2, k5, k6]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi05_03_02Rule009XPowerTimesPowerOfLinearInArctanOfXPowerSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v ((env "n") * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.result rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.integrals rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hs hF ⊢
  obtain ⟨n0, -⟩ := hc
  refine ⟨n⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have hK := hn
  have hS : P.powDefined v (n * ((m + 1) * n⁻¹ + -1 * 1)) := by
    have h1 := (L.alg.mul_int v n (-1) hn).1
    rw [show n * ((m + 1) * n⁻¹ + -1 * 1) = m + n * ((-1 : ℤ) : 𝕜) + 1 by push_cast; field_simp; ring]
    exact L.pow.defined_of_eq_add_int 1 (L.alg.add _ _ _ hm h1).1 (by push_cast; ring)
  have h := hs n0 v hv.2 hK _ hS
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq_add_int (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  have k3 : P.pow v m = P.pow (P.pow v n) ((m + 1) * n⁻¹ + -1 * 1) * P.pow v (n - 1) := by
    rw [h.eq, ← (L.alg.add _ _ _ h.base w1).2]; congr 1; field_simp; ring
  have k1 := h.defined
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [hv, k1, n0, not_false_eq_true, or_true, and_self]
  · rw [k3]
    field_simp

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. For a `p` that is no integer, `a ≥ 0` and `a > 0` or `b c > 0`. -/
def rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionPositiveVariable : CalculusRule := { rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution with
  id := rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .or (.int (.var "p")) (.ge (.var "a") (.int 0)),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.app2 .mul (.var "b") (.var "c")) (.int 0)))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 5.3.2 #10: every m and n where x is positive" }

/-- The heads `rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSmallExponents : CalculusRule := { rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution with
  id := rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 5.3.2 #10: every n from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionPositiveVariable_holds_real : rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionPositiveVariable, rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_arccot (a := env "a") (b := env "b") (c := env "c") (n := env "n") (p := env "p") (t := t) (hc.2.1.imp id fun h => h.elim le_of_lt fun h => h.ge) hc.2.2 ⟨h.2.1.1.2, h.2.2⟩
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, ⟨⟨.inl h1, hw.1⟩, trivial⟩, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "p")) (.ge (.var "a") (.int 0)), .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.app2 .mul (.var "b") (.var "c")) (.int 0)))]) (F' := undefinedOnBranchCutsOf rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSmallExponents_holds_real : rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSmallExponents_holds_complex : rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `c = 2`, `m = 0`, `b = 0`, and 1 for everything else. -/
def rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "c" then 2 else if v = "m" then 0 else if v = "b" then 0 else 1

/-- Over ℂ at `n = 2`, `c = 2`, `m = 0`, `b = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num [rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [eventually_inv_two_mul_sq_near_I] with v ⟨hv, hw⟩
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionPositiveVariable, rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    have k6 : v ^ (2 : ℂ) ≠ 0 := by simpa only [Complex.cpow_ofNat] using pow_ne_zero 2 hv
    have k7 : ∀ z : ℂ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow v z = v ^ z := fun _ => rfl
    have k8 : (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).arctanDefined ((v ^ (2 : ℕ))⁻¹ * 2⁻¹) := by
      have h := hw.1
      simp only [Complex.cpow_ofNat, mul_inv_rev] at h
      exact h
    simp [rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSquareSample, k0, k1, k2, k5, k6, k7, k8, hv]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi05_03_02Rule010XPowerTimesPowerOfLinearInArccotOfXPowerSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

end OSR.Rubi
