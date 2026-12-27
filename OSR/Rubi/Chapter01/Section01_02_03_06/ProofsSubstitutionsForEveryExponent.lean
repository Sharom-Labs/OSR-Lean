module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules001To022AndUnreleasedRule022AndVersion4_16Rules011To019
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowerOfPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.PolynomialHead
import OSR.Toolkit.PositivePointsOfProducts
import OSR.Toolkit.PowerVariable
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.SubstitutionDomain

/-!
# `x^m Pq(x^n) (a + b x^n + c x^(2 n))^p` with `y = x^n` or `y = x^(m + 1)` for every exponent

The rule 1.2.3.6 #5 of Rubi 4.17.3.0 needs an integer `(m + 1)/n`, and #22 an integer `n/(m + 1)`. Their variants do not:

* `PositiveVariable`: over ℝ, where `x > 0`, for every `n` and `m` with `n ≠ 0` for `y = x^n` and `m ≠ -1` for `y = x^(m + 1)`. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, if the exponent of `y` is real and from -1 to 1.

`Pq` is a polynomial in `PositiveVariable`, which only says that it has a value everywhere, and any function in `SmallExponents`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v ((env "n") * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")) :: .ne (.var "n") (.int 0) :: cs) F' rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.result rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2.2
  simp only [rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n2" = n2 at hc hs hF ⊢
  obtain ⟨rfl, n0, -⟩ := hc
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
  have hq := (L.alg.mul_int v n 2 hn).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hq
  norm_cast at hq
  simp only [hq] at hv
  simp only [hq]
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [hv, k1, n0, not_false_eq_true, or_true, and_self]
  · rw [k3]
    field_simp

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. For an exponent that is no integer, one coefficient of its sum must be positive. The polynomial may have any coefficients. -/
def rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution with
  id := rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.or (.gt (.var "b") (.int 0)) (.gt (.var "c") (.int 0)))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.6 #5: every m and n where x is positive" }

/-- The heads `rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := [Heads.isPolynomial]

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. `Pq` may be any function, not only a polynomial. -/
def rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution with
  id := rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.6 #5: every n from -1 to 1 except 0 and every m" }

/-- The heads `rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers_of_admits ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads, Heads.isPolynomial]) (fun E hE env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable, rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution] at hc h ⊢
    read_rule at hc h
    have hq : ∀ v : ℝ, (0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, env "n" = k) → (PowerExtension.realWithHeads E).pow v (2 * env "n") = (v ^ env "n") ^ 2 := fun v h => by
      have hq := (L.alg.mul_int v (env "n") 2 h).2
      rw [show env "n" * ((2 : ℤ) : ℝ) = 2 * env "n" by push_cast; ring] at hq
      exact_mod_cast hq
    have ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, env "n" = k := h.2.1.1
    simp only [hc.1, hq t ht] at h
    have hdom : ∀ v : ℝ, E.fnDefined "Pq" [v] := dom_of_isPolynomial_real hE hc.2.2.2.2
    obtain ⟨s, hs⟩ := exists_pos_near_of_real_binomial_and_quadratic (a := env "a") (b := env "b") (c := env "c") (d := 1) (e := 0) (n := env "n") (p := env "p") (q := 0) (t := t) (.inr (.inl one_pos)) hc.2.2.1 (.inr (.inl ⟨0, by simp⟩)) ht (.inl (by simp)) h.2.2
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      simp only [hc.1, hq v (.inl h1)]
      exact ⟨⟨.inl h1, .inl h1, hdom _⟩, ⟨.inl h1, .inl h1⟩, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.or (.gt (.var "b") (.int 0)) (.gt (.var "c") (.int 0)))), .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])]) (F' := undefinedOnBranchCutsOf rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents_holds_real : rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs

theorem rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `n2 = 4`, `m = 0`, `b = 0`, `c = 0`, and 1 for everything else. -/
def rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "n2" then 4 else if v = "m" then 0 else if v = "b" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n = 2`, `n2 = 4`, `m = 0`, `b = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (polynomialsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_isPolynomial_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> first | exact conditionHoldsWithPowers_isPolynomial_one _ | norm_num [rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable, rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    have k9 : ∀ l, (FieldInterpretation.complex.withHeadInterpretation (polynomialsEqualOne ℂ)).ext.fnDefined "Pq" l := fun _ => trivial
    simp [rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSquareSample, k0, k1, k2, k4, k5, k9, one_add_one_eq_two]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_02_03_06Rule005XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^((m + 1) s)` for `y = x^(m + 1)` and the exponent `s` of the new integrand. -/
theorem rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "m" + 1) ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m" + 1) → ∀ s, P.powDefined v ((env "m" + 1) * s) → IsPowerOfPowerAt P (env "m" + 1) s v) :
    SubstitutionHoldsForAllExponents I P "x" (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")) :: .ne (.app2 .add (.var "m") (.int 1)) (.int 0) :: cs) F' rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.result rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2.2
  simp only [rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n2" = n2 at hc hs hF ⊢
  obtain ⟨rfl, n0, -⟩ := hc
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
  have u1 : P.pow (m + 1) (-1) = (m + 1)⁻¹ := L.pow.pow_neg_one _
  have u2 : P.powDefined (m + 1) (-1) := by simpa using L.pow.int_defined (m + 1) (-1) n0
  have hq := (L.alg.mul_int v n 2 hn).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hq
  norm_cast at hq
  simp only [hq] at hv
  simp only [hq]
  have hq2 := L.alg.mul_int (P.pow v (m + 1)) (n * (m + 1)⁻¹) 2 h.defined
  rw [show n * (m + 1)⁻¹ * ((2 : ℤ) : 𝕜) = 2 * n * (m + 1)⁻¹ by push_cast; ring, h.eq, e0] at hq2
  norm_cast at hq2
  refine ⟨⟨by simp only [w1], L.pow.hasStrictDerivAt w1, mul_ne_zero n0 (by rw [em]; exact L.alg.ne_zero _ _ hm)⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [u1, u2, hv, k1, k3, hq2, n0, not_false_eq_true, or_true, and_self]
  · simp only [u1, k3, hq2.2, em]
    field_simp

/-- Over ℝ, where `x > 0`: every `m ≠ -1` and every `n`; `n/(m + 1)` need not be an integer. For an exponent that is no integer, one coefficient of its sum must be positive. The polynomial may have any coefficients. -/
def rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution with
  id := rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.or (.gt (.var "b") (.int 0)) (.gt (.var "c") (.int 0)))),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.6 #22: every m and n where x is positive" }

/-- The heads `rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := [Heads.isPolynomial]

/-- For every real `m + 1` from -1 to 1 except 0, and every `n`; `n/(m + 1)` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. `Pq` may be any function, not only a polynomial. -/
def rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution with
  id := rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ge (.app2 .add (.var "m") (.int 1)) (.int (-1)),
    .ge (.int 1) (.app2 .add (.var "m") (.int 1))]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.6 #22: every m + 1 from -1 to 1 except 0 and every n" }

/-- The heads `rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers_of_admits ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads, Heads.isPolynomial]) (fun E hE env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable, rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution] at hc h ⊢
    read_rule at hc h
    have hq : ∀ v : ℝ, (0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, env "n" = k) → (PowerExtension.realWithHeads E).pow v (2 * env "n") = (v ^ env "n") ^ 2 := fun v h => by
      have hq := (L.alg.mul_int v (env "n") 2 h).2
      rw [show env "n" * ((2 : ℤ) : ℝ) = 2 * env "n" by push_cast; ring] at hq
      exact_mod_cast hq
    have ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, env "n" = k := h.2.1.1
    simp only [hc.1, hq t ht] at h
    have hdom : ∀ v : ℝ, E.fnDefined "Pq" [v] := dom_of_isPolynomial_real hE hc.2.2.2.2
    obtain ⟨s, hs⟩ := exists_pos_near_of_real_binomial_and_quadratic (a := env "a") (b := env "b") (c := env "c") (d := 1) (e := 0) (n := env "n") (p := env "p") (q := 0) (t := t) (.inr (.inl one_pos)) hc.2.2.1 (.inr (.inl ⟨0, by simp⟩)) ht (.inl (by simp)) h.2.2
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      simp only [hc.1, hq v (.inl h1)]
      exact ⟨⟨.inl h1, .inl h1, hdom _⟩, ⟨.inl h1, .inl h1⟩, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.or (.gt (.var "b") (.int 0)) (.gt (.var "c") (.int 0)))), .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args [])]) (F' := undefinedOnBranchCutsOf rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents_holds_real : rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs

theorem rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (F' := undefinedOnBranchCutsOf rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n2 = 2`, `b = 0`, `c = 0`, and 1 for everything else. -/
def rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n2" then 2 else if v = "b" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n2 = 2`, `b = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^(m + 1)` is `-1`, and the new integrand contains `(-1)^(1/2)`, which has none. -/
theorem rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (polynomialsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_isPolynomial_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> first | exact conditionHoldsWithPowers_isPolynomial_one _ | norm_num [rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionPositiveVariable, rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    have k9 : ∀ l, (FieldInterpretation.complex.withHeadInterpretation (polynomialsEqualOne ℂ)).ext.fnDefined "Pq" l := fun _ => trivial
    simp [rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSquareSample, k0, k1, k2, k4, k5, k9, one_add_one_eq_two]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_02_03_06Rule022XPowerTimesPolynomialInXPowerTimesTrinomialPowerSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (polynomialsEqualOne ℂ)).pow Complex.I (1 + 1)) (1 + 1)⁻¹ := by simp only [h]
    rw [one_add_one_eq_two] at h2
    exact not_powDefined_I_sq h2

end OSR.Rubi
