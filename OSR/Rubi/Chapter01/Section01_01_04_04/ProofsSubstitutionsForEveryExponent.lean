module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_04.StatedRules001To011
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowerOfPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.PolynomialHead
import OSR.Toolkit.PositivePointsOfPowerSums
import OSR.Toolkit.PowerVariable
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.SubstitutionDomain

/-!
# `x^m Pq(x^n) (a x^j + b x^n)^p` with `y = x^n` or `y = x^(m + 1)` for every exponent

The rule 1.1.4.4 #2 of Rubi 4.17.3.0 needs an integer `(m + 1)/n`, and #7 an integer `n/(m + 1)`. Their variants do not:

* `PositiveVariable`: over ℝ, where `x > 0`, for every `n` and `m` with `n ≠ 0` for `y = x^n` and `m ≠ -1` for `y = x^(m + 1)`. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, if the exponent of `y` is real and from -1 to 1.

`Pq` is a polynomial in `PositiveVariable`, which only says that it has a value everywhere, and any function in `SmallExponents`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v ((env "n") * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.result rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.integrals rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "n" = n, env "a" = a, env "j" = j, env "b" = b, env "p" = p at hc hs hF ⊢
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
  have hj : P.powDefined v j := by simp only [hv]
  have ej : n * (j * n⁻¹) = j := by field_simp
  have kj := hs n0 v hv.2 hK (j * n⁻¹) (ej.symm ▸ hj)
  have kj3 := kj.eq.trans (congrArg (P.pow v) ej)
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq_add_int (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  have k3 : P.pow v m = P.pow (P.pow v n) ((m + 1) * n⁻¹ + -1 * 1) * P.pow v (n - 1) := by
    rw [h.eq, ← (L.alg.add _ _ _ h.base w1).2]; congr 1; field_simp; ring
  have k1 := h.defined
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [hv, k1, kj.defined, kj3, n0, not_false_eq_true, or_true, and_self]
  · rw [k3]
    simp only [kj3]
    field_simp

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. For a `p` that is no integer, `a` or `b` must be positive. The polynomial may have any coefficients. -/
def rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable : CalculusRule := { rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution with
  id := rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0))),
    .ne (.var "j") (.var "n"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.4.4 #2: every m and n where x is positive" }

/-- The heads `rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable.heads : List HeadSemantics := [Heads.isPolynomial]

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. `Pq` may be any function, not only a polynomial. -/
def rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents : CalculusRule := { rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution with
  id := rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.4.4 #2: every n from -1 to 1 except 0 and every m" }

/-- The heads `rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable_holds_real : rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers_of_admits ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable.heads, Heads.isPolynomial]) (fun E hE env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable, rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution] at hc h ⊢
    read_rule at hc h
    have hdom : ∀ v : ℝ, E.fnDefined "Pq" [v] := dom_of_isPolynomial_real hE hc.2.2.2.2
    obtain ⟨s, hs⟩ := exists_pos_near_of_real_power_sum (a := env "a") (b := env "b") (j := env "j") (k := env "n") (p := env "p") (t := t) hc.2.2.1 hc.2.1 h.2.2
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h1, hdom _⟩, ⟨.inl h1, .inl h1⟩, hw⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0))), .ne (.var "j") (.var "n"), .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])]) (F' := undefinedOnBranchCutsOf rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents_holds_real : rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs

theorem rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents_holds_complex : rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, `b = 0`, and 1 for everything else. -/
def rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "m" then 0 else if v = "b" then 0 else 1

/-- Over ℂ at `n = 2`, `m = 0`, `b = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (polynomialsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_isPolynomial_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> first | exact conditionHoldsWithPowers_isPolynomial_one _ | norm_num [rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable, rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    have k9 : ∀ l, (FieldInterpretation.complex.withHeadInterpretation (polynomialsEqualOne ℂ)).ext.fnDefined "Pq" l := fun _ => trivial
    have k6 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined u 1 := fun u hu => .inr ⟨hu, 1, by simp⟩
    have k7 := k6 _ (L.alg.ne_zero _ _ k1)
    have k8 := k6 _ (L.alg.ne_zero _ _ k2)
    simp [rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSquareSample, k0, k1, k2, k4, k5, k9, one_add_one_eq_two, k7, k8]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^((m + 1) s)` for `y = x^(m + 1)` and the exponent `s` of the new integrand. -/
theorem rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "m" + 1) ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m" + 1) → ∀ s, P.powDefined v ((env "m" + 1) * s) → IsPowerOfPowerAt P (env "m" + 1) s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.app2 .add (.var "m") (.int 1)) (.int 0) :: cs) F' rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.result rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.integrals rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "n" = n, env "a" = a, env "j" = j, env "b" = b, env "p" = p at hc hs hF ⊢
  obtain ⟨n0, -⟩ := hc
  refine ⟨(m + 1)⁻¹, fun v => (m + 1) * P.pow v (m + 1 - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have w1 : P.powDefined v (m + 1) := L.pow.defined_of_eq_add_int 1 hm (by push_cast; ring)
  have hK := w1
  have e0 : (m + 1) * (n * (m + 1)⁻¹) = n := by field_simp
  have h := hs n0 v hv.2 hK (n * (m + 1)⁻¹) (e0.symm ▸ hn)
  have hj : P.powDefined v j := by simp only [hv]
  have ej : (m + 1) * (j * (m + 1)⁻¹) = j := by field_simp
  have kj := hs n0 v hv.2 hK (j * (m + 1)⁻¹) (ej.symm ▸ hj)
  have kj3 := kj.eq.trans (congrArg (P.pow v) ej)
  have k1 := h.defined
  have k3 := h.eq.trans (congrArg (P.pow v) e0)
  have em : m + 1 - 1 = m := by ring
  have u1 : P.pow (m + 1) (-1) = (m + 1)⁻¹ := L.pow.pow_neg_one _
  have u2 : P.powDefined (m + 1) (-1) := by simpa using L.pow.int_defined (m + 1) (-1) n0
  refine ⟨⟨by simp only [w1], L.pow.hasStrictDerivAt w1, mul_ne_zero n0 (by rw [em]; exact L.alg.ne_zero _ _ hm)⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [u1, u2, hv, k1, k3, kj.defined, kj3, n0, not_false_eq_true, or_true, and_self]
  · simp only [u1, k3, kj3, em]
    field_simp

/-- Over ℝ, where `x > 0`: every `m ≠ -1` and every `n`; `n/(m + 1)` need not be an integer. For a `p` that is no integer, `a` or `b` must be positive. The polynomial may have any coefficients. -/
def rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable : CalculusRule := { rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution with
  id := rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0))),
    .ne (.var "j") (.var "n"),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.4.4 #7: every m and n where x is positive" }

/-- The heads `rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable` uses, with their registered meanings. -/
noncomputable def rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable.heads : List HeadSemantics := [Heads.isPolynomial]

/-- For every real `m + 1` from -1 to 1 except 0, and every `n`; `n/(m + 1)` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. `Pq` may be any function, not only a polynomial. -/
def rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents : CalculusRule := { rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution with
  id := rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ge (.app2 .add (.var "m") (.int 1)) (.int (-1)),
    .ge (.int 1) (.app2 .add (.var "m") (.int 1))]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.4.4 #7: every m + 1 from -1 to 1 except 0 and every n" }

/-- The heads `rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable_holds_real : rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers_of_admits ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable.heads, Heads.isPolynomial]) (fun E hE env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable, rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution] at hc h ⊢
    read_rule at hc h
    have hdom : ∀ v : ℝ, E.fnDefined "Pq" [v] := dom_of_isPolynomial_real hE hc.2.2.2.2
    obtain ⟨s, hs⟩ := exists_pos_near_of_real_power_sum (a := env "a") (b := env "b") (j := env "j") (k := env "n") (p := env "p") (t := t) hc.2.2.1 hc.2.1 h.2.2
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h1, hdom _⟩, ⟨.inl h1, .inl h1⟩, hw⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0))), .ne (.var "j") (.var "n"), .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])]) (F' := undefinedOnBranchCutsOf rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents_holds_real : rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs

theorem rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents_holds_complex : rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (F' := undefinedOnBranchCutsOf rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `b = 0`, and 1 for everything else. -/
def rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "b" then 0 else 1

/-- Over ℂ at `n = 2`, `b = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^(m + 1)` is `-1`, and the new integrand contains `(-1)^(1/2)`, which has none. -/
theorem rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (polynomialsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_isPolynomial_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> first | exact conditionHoldsWithPowers_isPolynomial_one _ | norm_num [rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionPositiveVariable, rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    have k9 : ∀ l, (FieldInterpretation.complex.withHeadInterpretation (polynomialsEqualOne ℂ)).ext.fnDefined "Pq" l := fun _ => trivial
    have k6 : ∀ u : ℂ, u ≠ 0 → (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined u 1 := fun u hu => .inr ⟨hu, 1, by simp⟩
    have k7 := k6 _ (L.alg.ne_zero _ _ k1)
    have k8 := k6 _ (L.alg.ne_zero _ _ k2)
    simp [rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSquareSample, k0, k1, k2, k4, k5, k9, one_add_one_eq_two, k7, k8]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).pow Complex.I (1 + 1)) (1 + 1)⁻¹ := by simp only [h]
    rw [one_add_one_eq_two] at h2
    exact not_powDefined_I_sq h2

end OSR.Rubi
