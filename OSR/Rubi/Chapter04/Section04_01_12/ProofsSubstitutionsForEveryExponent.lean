module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules027To050OfXPowerTimesSinOrCosOfBinomial
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules055To094OfPowerTimesPowersOfSinOrCosOfBinomial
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
# `x^m (a + b sin(c + d x^n))^p`, and with `cos`, with `y = x^n` or `y = x^(m + 1)` for every exponent

The rules 4.1.12 #29 and #30 of Rubi 4.17.3.0 need an integer `(m + 1)/n`, and #69 and #70 an integer `n/(m + 1)`. Their variants do not:

* `PositiveVariable`: over ℝ, where `x > 0`, for every `n` and `m` with `n ≠ 0` for `y = x^n` and `m ≠ -1` for `y = x^(m + 1)`. No other condition is needed, because the functions are periodic. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, if the exponent of `y` is real and from -1 to 1. Nothing is asked of the other parameters.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v ((env "n") * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.result rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.integrals rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution] at hF ⊢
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
def rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable : CalculusRule := { rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution with
  id := rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0)]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 4.1.12 #29: every m and n where x is positive" }

/-- The heads `rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents : CalculusRule := { rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution with
  id := rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 4.1.12 #29: every n from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable_holds_real : rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable, rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_periodic continuousWhereDefined_sin (fun _ _ _ => trivial) Real.sin_add_int_mul_two_pi (a := env "a") (b := env "b") (c := env "c") (d := env "d") (n := env "n") (p := env "p") (t := t) ⟨trivial, h.2.2⟩
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h1, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_power_of_power L (cs := []) (F' := undefinedOnBranchCutsOf rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents_holds_real : rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents_holds_complex : rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, `b = 0`, `d = 0`, `c = 0`, and 1 for everything else. -/
def rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "m" then 0 else if v = "b" then 0 else if v = "d" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n = 2`, `m = 0`, `b = 0`, `d = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable_not_holds_complex : ¬rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl
    norm_num [rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable, rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    simp [rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSquareSample, k0, k1, k2, k5]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v ((env "n") * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.result rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.integrals rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution] at hF ⊢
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
def rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable : CalculusRule := { rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution with
  id := rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0)]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 4.1.12 #30: every m and n where x is positive" }

/-- The heads `rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents : CalculusRule := { rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution with
  id := rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 4.1.12 #30: every n from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable_holds_real : rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable, rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_periodic continuousWhereDefined_cos (fun _ _ _ => trivial) Real.cos_add_int_mul_two_pi (a := env "a") (b := env "b") (c := env "c") (d := env "d") (n := env "n") (p := env "p") (t := t) ⟨trivial, h.2.2⟩
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h1, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_power_of_power L (cs := []) (F' := undefinedOnBranchCutsOf rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents_holds_real : rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents_holds_complex : rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, `b = 0`, `d = 0`, `c = 0`, and 1 for everything else. -/
def rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "m" then 0 else if v = "b" then 0 else if v = "d" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n = 2`, `m = 0`, `b = 0`, `d = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable_not_holds_complex : ¬rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl
    norm_num [rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable, rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    simp [rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSquareSample, k0, k1, k2, k5]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^((m + 1) s)` for `y = x^(m + 1)` and the exponent `s` of the new integrand. -/
theorem rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "m" + 1) ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m" + 1) → ∀ s, P.powDefined v ((env "m" + 1) * s) → IsPowerOfPowerAt P (env "m" + 1) s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.app2 .add (.var "m") (.int 1)) (.int 0) :: cs) F' rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.result rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.integrals rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at hc hs hF ⊢
  obtain ⟨n0, -⟩ := hc
  refine ⟨(m + 1)⁻¹, fun v => (m + 1) * P.pow v (m + 1 - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have w1 : P.powDefined v (m + 1) := L.pow.defined_of_eq_add_int 1 hm (by push_cast; ring)
  have hK := w1
  have e0 : (m + 1) * (n * (m + 1)⁻¹) = n := by field_simp
  have h := hs n0 v hv.2 hK (n * (m + 1)⁻¹) (e0.symm ▸ hn)
  have k1 := h.defined
  have k3 := h.eq.trans (congrArg (P.pow v) e0)
  have em : m + 1 - 1 = m := by ring
  refine ⟨⟨by simp only [w1], L.pow.hasStrictDerivAt w1, mul_ne_zero n0 (by rw [em]; exact L.alg.ne_zero _ _ hm)⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [hv, k1, k3, n0, not_false_eq_true, or_true, and_self]
  · simp only [k3, em]
    field_simp

/-- Over ℝ, where `x > 0`: every `m ≠ -1` and every `n`; `n/(m + 1)` need not be an integer. -/
def rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable : CalculusRule := { rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution with
  id := rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 4.1.12 #69: every m and n where x is positive" }

/-- The heads `rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `m + 1` from -1 to 1 except 0, and every `n`; `n/(m + 1)` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents : CalculusRule := { rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution with
  id := rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ge (.app2 .add (.var "m") (.int 1)) (.int (-1)),
    .ge (.int 1) (.app2 .add (.var "m") (.int 1))]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 4.1.12 #69: every m + 1 from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable_holds_real : rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable, rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_periodic continuousWhereDefined_sin (fun _ _ _ => trivial) Real.sin_add_int_mul_two_pi (a := env "a") (b := env "b") (c := env "c") (d := env "d") (n := env "n") (p := env "p") (t := t) ⟨trivial, h.2.2⟩
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h1, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_power_of_power L (cs := []) (F' := undefinedOnBranchCutsOf rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents_holds_real : rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents_holds_complex : rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (F' := undefinedOnBranchCutsOf rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `b = 0`, `d = 0`, `c = 0`, and 1 for everything else. -/
def rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "b" then 0 else if v = "d" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `b = 0`, `d = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^(m + 1)` is `-1`, and the new integrand contains `(-1)^(1/2)`, which has none. -/
theorem rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable_not_holds_complex : ¬rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl
    norm_num [rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionPositiveVariable, rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    simp [rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSquareSample, k0, k1, k2, k5]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi04_01_12Rule069XPowerTimesPowerOfLinearInSinOfBinomialSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I (1 + 1)) (1 + 1)⁻¹ := by simp only [h]
    rw [one_add_one_eq_two] at h2
    exact not_powDefined_I_sq h2

/-- The rule for an integrand that may leave points out, where `y^s = x^((m + 1) s)` for `y = x^(m + 1)` and the exponent `s` of the new integrand. -/
theorem rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "m" + 1) ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m" + 1) → ∀ s, P.powDefined v ((env "m" + 1) * s) → IsPowerOfPowerAt P (env "m" + 1) s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.app2 .add (.var "m") (.int 1)) (.int 0) :: cs) F' rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.result rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.integrals rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at hc hs hF ⊢
  obtain ⟨n0, -⟩ := hc
  refine ⟨(m + 1)⁻¹, fun v => (m + 1) * P.pow v (m + 1 - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have w1 : P.powDefined v (m + 1) := L.pow.defined_of_eq_add_int 1 hm (by push_cast; ring)
  have hK := w1
  have e0 : (m + 1) * (n * (m + 1)⁻¹) = n := by field_simp
  have h := hs n0 v hv.2 hK (n * (m + 1)⁻¹) (e0.symm ▸ hn)
  have k1 := h.defined
  have k3 := h.eq.trans (congrArg (P.pow v) e0)
  have em : m + 1 - 1 = m := by ring
  refine ⟨⟨by simp only [w1], L.pow.hasStrictDerivAt w1, mul_ne_zero n0 (by rw [em]; exact L.alg.ne_zero _ _ hm)⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [hv, k1, k3, n0, not_false_eq_true, or_true, and_self]
  · simp only [k3, em]
    field_simp

/-- Over ℝ, where `x > 0`: every `m ≠ -1` and every `n`; `n/(m + 1)` need not be an integer. -/
def rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable : CalculusRule := { rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution with
  id := rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 4.1.12 #70: every m and n where x is positive" }

/-- The heads `rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `m + 1` from -1 to 1 except 0, and every `n`; `n/(m + 1)` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents : CalculusRule := { rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution with
  id := rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ge (.app2 .add (.var "m") (.int 1)) (.int (-1)),
    .ge (.int 1) (.app2 .add (.var "m") (.int 1))]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 4.1.12 #70: every m + 1 from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable_holds_real : rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable, rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_periodic continuousWhereDefined_cos (fun _ _ _ => trivial) Real.cos_add_int_mul_two_pi (a := env "a") (b := env "b") (c := env "c") (d := env "d") (n := env "n") (p := env "p") (t := t) ⟨trivial, h.2.2⟩
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h1, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_power_of_power L (cs := []) (F' := undefinedOnBranchCutsOf rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents_holds_real : rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents_holds_complex : rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (F' := undefinedOnBranchCutsOf rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `b = 0`, `d = 0`, `c = 0`, and 1 for everything else. -/
def rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "b" then 0 else if v = "d" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `b = 0`, `d = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^(m + 1)` is `-1`, and the new integrand contains `(-1)^(1/2)`, which has none. -/
theorem rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable_not_holds_complex : ¬rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl
    norm_num [rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionPositiveVariable, rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    simp [rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSquareSample, k0, k1, k2, k5]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi04_01_12Rule070XPowerTimesPowerOfLinearInCosOfBinomialSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I (1 + 1)) (1 + 1)⁻¹ := by simp only [h]
    rw [one_add_one_eq_two] at h2
    exact not_powDefined_I_sq h2

end OSR.Rubi
