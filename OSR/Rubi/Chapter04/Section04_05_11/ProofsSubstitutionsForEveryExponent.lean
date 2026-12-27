module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_11.StatedRules001To018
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
# `x^m (a + b sec(c + d x^n))^p`, and with `csc`, with `y = x^n` for every exponent

The rules 4.5.11 #9 and #10 of Rubi 4.17.3.0 need an integer `(m + 1)/n`, and #1 and #2 an integer `1/n`. Their variants do not:

* `PositiveVariable`: over ℝ, where `x > 0`, for every `m` and every `n ≠ 0`. No other condition is needed, because the functions are periodic. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, if the exponent of `y` is real and from -1 to 1. Nothing is asked of the other parameters.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v (env "n" * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.result rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.integrals rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at hc hs hF ⊢
  obtain ⟨n0, -⟩ := hc
  refine ⟨n⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hn : P.powDefined v n := by simp only [hv]
  have v0 : v ≠ 0 := L.pow.ne_zero _ _ hn
  have h1 := L.pow.int_defined v 1 v0
  have h2 := (L.alg.mul_int v n (-1) hn).1
  have hS : P.powDefined v (n * (1 * n⁻¹ + -1 * 1)) := by
    rw [show n * (1 * n⁻¹ + -1 * 1) = ((1 : ℤ) : 𝕜) + n * ((-1 : ℤ) : 𝕜) by push_cast; field_simp]
    exact (L.alg.add _ _ _ h1 h2).1
  have h := hs n0 v hv.2 hn _ hS
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq_add_int (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  have k3 : P.pow (P.pow v n) (1 * n⁻¹ + -1 * 1) * P.pow v (n - 1) = 1 := by
    rw [h.eq, ← (L.alg.add _ _ _ h.base w1).2, show n * (1 * n⁻¹ + -1 * 1) + (n - 1) = ((0 : ℤ) : 𝕜) by push_cast; field_simp; ring, L.pow.pow_int, zpow_zero]
  have k1 := h.defined
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [hv, k1, n0, not_false_eq_true, or_true, and_self]
  · generalize P.pow (P.pow v n) (1 * n⁻¹ + -1 * 1) = A at k3 ⊢
    generalize P.pow v (n - 1) = B at k3 ⊢
    have k4 : ∀ C : 𝕜, C = n⁻¹ * (A * C * (n * B)) := fun C => by
      rw [show n⁻¹ * (A * C * (n * B)) = A * B * (n⁻¹ * n) * C by ring, k3, inv_mul_cancel₀ n0, one_mul, one_mul]
    exact k4 _

/-- Over ℝ, where `x > 0`: every `n ≠ 0`; `1/n` need not be an integer. -/
def rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionPositiveVariable : CalculusRule := { rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution with
  id := rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0)]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 4.5.11 #1: every n where x is positive" }

/-- The heads `rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0; `1/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSmallExponents : CalculusRule := { rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution with
  id := rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 4.5.11 #1: every n from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionPositiveVariable_holds_real : rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionPositiveVariable, rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_periodic continuousWhereDefined_sec real_cos_ne_zero_add real_sec_add_int_mul_two_pi (a := env "a") (b := env "b") (c := env "c") (d := env "d") (n := env "n") (p := env "p") (t := t) ⟨h.1.2, h.2⟩
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, hw.1⟩, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_holds_of_power_of_power L (cs := []) (F' := undefinedOnBranchCutsOf rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSmallExponents_holds_real : rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSmallExponents_holds_complex : rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `b = 0`, `d = 0`, `c = 0`, and 1 for everything else. -/
def rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "b" then 0 else if v = "d" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n = 2`, `b = 0`, `d = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionPositiveVariable_not_holds_complex : ¬rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl
    norm_num [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionPositiveVariable, rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    have k6 : (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).fnDefined .sec 0 := show Complex.cos 0 ≠ 0 by simp
    simp [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSquareSample, k0, k1, k2, k5, k6]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v ((env "n") * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.result rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.integrals rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution] at hF ⊢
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

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. -/
def rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionPositiveVariable : CalculusRule := { rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution with
  id := rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0)]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 4.5.11 #9: every m and n where x is positive" }

/-- The heads `rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSmallExponents : CalculusRule := { rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution with
  id := rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 4.5.11 #9: every n from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionPositiveVariable_holds_real : rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionPositiveVariable, rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_periodic continuousWhereDefined_sec real_cos_ne_zero_add real_sec_add_int_mul_two_pi (a := env "a") (b := env "b") (c := env "c") (d := env "d") (n := env "n") (p := env "p") (t := t) ⟨h.2.1.2, h.2.2⟩
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, ⟨.inl h1, hw.1⟩, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution_holds_of_power_of_power L (cs := []) (F' := undefinedOnBranchCutsOf rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSmallExponents_holds_real : rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSmallExponents_holds_complex : rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, `b = 0`, `d = 0`, `c = 0`, and 1 for everything else. -/
def rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "m" then 0 else if v = "b" then 0 else if v = "d" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n = 2`, `m = 0`, `b = 0`, `d = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionPositiveVariable_not_holds_complex : ¬rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl
    norm_num [rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionPositiveVariable, rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    have k6 : (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).fnDefined .sec 0 := show Complex.cos 0 ≠ 0 by simp
    simp [rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSquareSample, k0, k1, k2, k5, k6]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi04_05_11Rule009XPowerTimesPowerOfLinearInSecOfBinomialSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v (env "n" * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.result rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.integrals rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at hc hs hF ⊢
  obtain ⟨n0, -⟩ := hc
  refine ⟨n⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hn : P.powDefined v n := by simp only [hv]
  have v0 : v ≠ 0 := L.pow.ne_zero _ _ hn
  have h1 := L.pow.int_defined v 1 v0
  have h2 := (L.alg.mul_int v n (-1) hn).1
  have hS : P.powDefined v (n * (1 * n⁻¹ + -1 * 1)) := by
    rw [show n * (1 * n⁻¹ + -1 * 1) = ((1 : ℤ) : 𝕜) + n * ((-1 : ℤ) : 𝕜) by push_cast; field_simp]
    exact (L.alg.add _ _ _ h1 h2).1
  have h := hs n0 v hv.2 hn _ hS
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq_add_int (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  have k3 : P.pow (P.pow v n) (1 * n⁻¹ + -1 * 1) * P.pow v (n - 1) = 1 := by
    rw [h.eq, ← (L.alg.add _ _ _ h.base w1).2, show n * (1 * n⁻¹ + -1 * 1) + (n - 1) = ((0 : ℤ) : 𝕜) by push_cast; field_simp; ring, L.pow.pow_int, zpow_zero]
  have k1 := h.defined
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [hv, k1, n0, not_false_eq_true, or_true, and_self]
  · generalize P.pow (P.pow v n) (1 * n⁻¹ + -1 * 1) = A at k3 ⊢
    generalize P.pow v (n - 1) = B at k3 ⊢
    have k4 : ∀ C : 𝕜, C = n⁻¹ * (A * C * (n * B)) := fun C => by
      rw [show n⁻¹ * (A * C * (n * B)) = A * B * (n⁻¹ * n) * C by ring, k3, inv_mul_cancel₀ n0, one_mul, one_mul]
    exact k4 _

/-- Over ℝ, where `x > 0`: every `n ≠ 0`; `1/n` need not be an integer. -/
def rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionPositiveVariable : CalculusRule := { rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution with
  id := rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0)]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 4.5.11 #2: every n where x is positive" }

/-- The heads `rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0; `1/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSmallExponents : CalculusRule := { rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution with
  id := rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 4.5.11 #2: every n from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionPositiveVariable_holds_real : rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionPositiveVariable, rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_periodic continuousWhereDefined_csc real_sin_ne_zero_add real_csc_add_int_mul_two_pi (a := env "a") (b := env "b") (c := env "c") (d := env "d") (n := env "n") (p := env "p") (t := t) ⟨h.1.2, h.2⟩
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, hw.1⟩, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_holds_of_power_of_power L (cs := []) (F' := undefinedOnBranchCutsOf rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSmallExponents_holds_real : rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSmallExponents_holds_complex : rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `c = π / 2`, `b = 0`, `d = 0`, and 1 for everything else. -/
def rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "c" then Real.pi / 2 else if v = "b" then 0 else if v = "d" then 0 else 1

/-- Over ℂ at `n = 2`, `c = π / 2`, `b = 0`, `d = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionPositiveVariable_not_holds_complex : ¬rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl
    norm_num [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionPositiveVariable, rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    have k6 : (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).fnDefined .csc (Real.pi / 2) := show Complex.sin (Real.pi / 2) ≠ 0 by simp
    simp [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSquareSample, k0, k1, k2, k5, k6]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v ((env "n") * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.result rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.integrals rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution] at hF ⊢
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

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. -/
def rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionPositiveVariable : CalculusRule := { rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution with
  id := rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0)]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 4.5.11 #10: every m and n where x is positive" }

/-- The heads `rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSmallExponents : CalculusRule := { rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution with
  id := rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 4.5.11 #10: every n from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionPositiveVariable_holds_real : rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionPositiveVariable, rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_periodic continuousWhereDefined_csc real_sin_ne_zero_add real_csc_add_int_mul_two_pi (a := env "a") (b := env "b") (c := env "c") (d := env "d") (n := env "n") (p := env "p") (t := t) ⟨h.2.1.2, h.2.2⟩
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, ⟨.inl h1, hw.1⟩, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution_holds_of_power_of_power L (cs := []) (F' := undefinedOnBranchCutsOf rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSmallExponents_holds_real : rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSmallExponents_holds_complex : rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `c = π / 2`, `m = 0`, `b = 0`, `d = 0`, and 1 for everything else. -/
def rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "c" then Real.pi / 2 else if v = "m" then 0 else if v = "b" then 0 else if v = "d" then 0 else 1

/-- Over ℂ at `n = 2`, `c = π / 2`, `m = 0`, `b = 0`, `d = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionPositiveVariable_not_holds_complex : ¬rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl
    norm_num [rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionPositiveVariable, rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    have k6 : (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).fnDefined .csc (Real.pi / 2) := show Complex.sin (Real.pi / 2) ≠ 0 by simp
    simp [rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSquareSample, k0, k1, k2, k5, k6]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi04_05_11Rule010XPowerTimesPowerOfLinearInCscOfBinomialSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

end OSR.Rubi
