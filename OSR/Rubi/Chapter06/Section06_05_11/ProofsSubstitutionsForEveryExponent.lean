module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_05_11.StatedRules001To018
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowerOfPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.PositivePointsOfFunctions
import OSR.Toolkit.PowerVariable
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.SubstitutionDomain

/-!
# `x^m (a + b sech(c + d x^n))^p`, and with `csch`, with `y = x^n` for every exponent

The rules 6.5.11 #9 and #10 of Rubi 4.17.3.0 need an integer `(m + 1)/n`. Their variants do not:

* `PositiveVariable`: over ℝ, where `x > 0`, for every `m` and every `n ≠ 0`. If `p` is no integer, a condition says that the base is positive somewhere for `x > 0`. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, if the exponent of `y` is real and from -1 to 1. Nothing is asked of the other parameters.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v ((env "n") * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.result rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.integrals rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at hc hs hF ⊢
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

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. For a `p` that is no integer, `a + b sech c` must be positive. -/
def rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionPositiveVariable : CalculusRule := { rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution with
  id := rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.var "c")))) (.int 0))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 6.5.11 #9: every m and n where x is positive" }

/-- The heads `rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSmallExponents : CalculusRule := { rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution with
  id := rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 6.5.11 #9: every n from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionPositiveVariable_holds_real : rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionPositiveVariable, rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_injective continuousWhereDefined_sech (fun _ _ => trivial) abs_eq_of_sech_eq (a := env "a") (b := env "b") (c := env "c") (d := env "d") (n := env "n") (p := env "p") (t := t) (hc.2.elim .inl fun h => .inr (.inl h)) ⟨h.2.1.2, h.2.2⟩
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, ⟨.inl h1, hw.1⟩, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "p")) (.gt (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sech (.var "c")))) (.int 0))]) (F' := undefinedOnBranchCutsOf rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSmallExponents_holds_real : rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSmallExponents_holds_complex : rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, `b = 0`, `d = 0`, `c = 0`, and 1 for everything else. -/
def rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "m" then 0 else if v = "b" then 0 else if v = "d" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n = 2`, `m = 0`, `b = 0`, `d = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionPositiveVariable_not_holds_complex : ¬rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> norm_num [rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionPositiveVariable, rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    have k6 : (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).fnDefined .sech 0 := show Complex.cosh 0 ≠ 0 by simp
    simp [rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSquareSample, k0, k1, k2, k5, k6]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi06_05_11Rule009XPowerTimesPowerOfLinearInSechOfBinomialSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v ((env "n") * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.result rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.integrals rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at hc hs hF ⊢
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

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. For a `p` that is no integer, `a + b csch c` must be positive. -/
def rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionPositiveVariable : CalculusRule := { rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution with
  id := rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.var "c")))) (.int 0))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 6.5.11 #10: every m and n where x is positive" }

/-- The heads `rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSmallExponents : CalculusRule := { rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution with
  id := rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 6.5.11 #10: every n from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionPositiveVariable_holds_real : rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionPositiveVariable, rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_injective continuousWhereDefined_csch (fun _ h => Real.sinh_ne_zero.2 h) abs_eq_of_csch_eq (a := env "a") (b := env "b") (c := env "c") (d := env "d") (n := env "n") (p := env "p") (t := t) (hc.2.elim .inl fun h => .inr (.inl h)) ⟨h.2.1.2, h.2.2⟩
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, ⟨.inl h1, hw.1⟩, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "p")) (.gt (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csch (.var "c")))) (.int 0))]) (F' := undefinedOnBranchCutsOf rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSmallExponents_holds_real : rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSmallExponents_holds_complex : rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `c = π / 2 i`, `m = 0`, `b = 0`, `d = 0`, and 1 for everything else. -/
def rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "c" then Real.pi / 2 * Complex.I else if v = "m" then 0 else if v = "b" then 0 else if v = "d" then 0 else 1

/-- Over ℂ at `n = 2`, `c = π / 2 i`, `m = 0`, `b = 0`, `d = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionPositiveVariable_not_holds_complex : ¬rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> norm_num [rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionPositiveVariable, rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    have k6 : (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).fnDefined .csch (Real.pi / 2 * Complex.I) := show Complex.sinh (Real.pi / 2 * Complex.I) ≠ 0 by simp [Complex.sinh_mul_I]
    simp [rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSquareSample, k0, k1, k2, k5, k6]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi06_05_11Rule010XPowerTimesPowerOfLinearInCschOfBinomialSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

end OSR.Rubi
