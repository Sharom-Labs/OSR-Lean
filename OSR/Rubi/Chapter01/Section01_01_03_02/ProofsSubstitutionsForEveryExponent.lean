module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowerOfPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.PositivePointsOfProducts
import OSR.Toolkit.PowerVariable
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.SubstitutionDomain

/-!
# `x^m (a + b x^n)^p` and `x^m (a₁ + b₁ x^n)^p (a₂ + b₂ x^n)^p` with `y = x^n` or `y = x^(m + 1)` for every exponent

The rule 1.1.3.2 #8 of Rubi 4.17.3.0 needs an integer `(m + 1)/n`, #9 an integer `(m + 1)/(2 n)`, #83 an integer `n/(m + 1)`, and #84 the same for integers `m` and `n`. Their variants do not (for #84, the second one is in `StatedPowerSubstitution`):

* `PositiveVariable`: over ℝ, where `x > 0`, for every `n` and `m` with `n ≠ 0` for `y = x^n` and `m ≠ -1` for `y = x^(m + 1)`. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, if the exponent of `y` is real and from -1 to 1.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m") → P.powDefined v (env "n") →
      IsPowerOfPowerAt P (env "n") ((env "m" + 1) * (env "n")⁻¹ + -1 * 1) v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.result rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hs hF ⊢
  obtain ⟨n0, -⟩ := hc
  refine ⟨n⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have h := hs n0 v hv.2 hm hn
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

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. For an exponent that is no integer, one coefficient of its sum must be positive. -/
def rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.2 #8: every m and n where x is positive" }

/-- The heads `rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.2 #8: every n from -1 to 1 except 0 and every m" }

/-- The heads `rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_three_real_binomials (a := (env "a")) (b := (env "b")) (c := 1) (d := 0) (e := 1) (f := 0) (n := env "n") (p := (env "p")) (q := 0) (r := 0) (t := t) hc.2 (.inr (.inl one_pos)) (.inr (.inl one_pos)) h.2.1 h.2.2 (.inl (by simp)) (.inl (by simp))
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h1, hw.1⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)))]) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSmallExponents_holds_real : rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hm hn => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn (powDefined_mul_ratio_sub_one_real n0 hm hn)

theorem rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, `b = 0`, and 1 for everything else. -/
def rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "m" then 0 else if v = "b" then 0 else 1

/-- Over ℂ at `n = 2`, `m = 0`, `b = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> norm_num [rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    simp [rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSquareSample, k0, k1, k2, k4, k5]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_01_03_02Rule008XPowerTimesBinomialPowerSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m") → P.powDefined v (env "n") →
      IsPowerOfPowerAt P (env "n") ((env "m" + 1) * (env "n")⁻¹ + -1 * 1) v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.result rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2, env "b2" = b2 at hc hs hF ⊢
  obtain ⟨n0, -⟩ := hc
  refine ⟨n⁻¹, fun v => n * P.pow v (n - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have h := hs n0 v hv.2 hm hn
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

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. For an exponent that is no integer, one coefficient of its sum must be positive. -/
def rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable : CalculusRule := { rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .or (.int (.var "p")) (.or (.gt (.var "a1") (.int 0)) (.gt (.var "b1") (.int 0))),
    .or (.int (.var "p")) (.or (.gt (.var "a2") (.int 0)) (.gt (.var "b2") (.int 0)))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.2 #9: every m and n where x is positive" }

/-- The heads `rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSmallExponents : CalculusRule := { rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.2 #9: every n from -1 to 1 except 0 and every m" }

/-- The heads `rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable_holds_real : rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable, rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_three_real_binomials (a := (env "a1")) (b := (env "b1")) (c := (env "a2")) (d := (env "b2")) (e := 1) (f := 0) (n := env "n") (p := (env "p")) (q := (env "p")) (r := 0) (t := t) hc.2.1 hc.2.2 (.inr (.inl one_pos)) h.1.2.1 h.1.2.2 h.2.2 (.inl (by simp))
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h1, hw.1⟩, .inl h1, hw.2.1⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "p")) (.or (.gt (.var "a1") (.int 0)) (.gt (.var "b1") (.int 0))), .or (.int (.var "p")) (.or (.gt (.var "a2") (.int 0)) (.gt (.var "b2") (.int 0)))]) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSmallExponents_holds_real : rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hm hn => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn (powDefined_mul_ratio_sub_one_real n0 hm hn)

theorem rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSmallExponents_holds_complex : rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, `b1 = 0`, `b2 = 0`, and 1 for everything else. -/
def rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "m" then 0 else if v = "b1" then 0 else if v = "b2" then 0 else 1

/-- Over ℂ at `n = 2`, `m = 0`, `b1 = 0`, `b2 = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num [rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable, rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    simp [rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSquareSample, k0, k1, k2, k4, k5]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_01_03_02Rule009XPowerTimesTwoBinomialPowersSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^((m + 1) s)` for `y = x^(m + 1)` and the exponent `s` of the new integrand. -/
theorem rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "m" + 1) ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m") → P.powDefined v (env "n") →
      IsPowerOfPowerAt P (env "m" + 1) (env "n" * (env "m" + 1)⁻¹) v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.app2 .add (.var "m") (.int 1)) (.int 0) :: cs) F' rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution.result rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution.integrals rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at hc hs hF ⊢
  obtain ⟨n0, -⟩ := hc
  refine ⟨(m + 1)⁻¹, fun v => (m + 1) * P.pow v (m + 1 - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have h := hs n0 v hv.2 hm hn
  have w1 : P.powDefined v (m + 1) := L.pow.defined_of_eq_add_int 1 hm (by push_cast; ring)
  have e0 : (m + 1) * (n * (m + 1)⁻¹) = n := by field_simp
  have k1 := h.defined
  have k3 := h.eq.trans (congrArg (P.pow v) e0)
  have em : m + 1 - 1 = m := by ring
  refine ⟨⟨by simp only [w1], L.pow.hasStrictDerivAt w1, mul_ne_zero n0 (by rw [em]; exact L.alg.ne_zero _ _ hm)⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [hv, k1, k3, n0, not_false_eq_true, or_true, and_self]
  · simp only [k3, em]
    field_simp

/-- Over ℝ, where `x > 0`: every `m ≠ -1` and every `n`; `n/(m + 1)` need not be an integer. For an exponent that is no integer, one coefficient of its sum must be positive. -/
def rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.2 #83: every m and n where x is positive" }

/-- The heads `rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `m + 1` from -1 to 1 except 0, and every `n`; `n/(m + 1)` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ge (.app2 .add (.var "m") (.int 1)) (.int (-1)),
    .ge (.int 1) (.app2 .add (.var "m") (.int 1))]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.2 #83: every m + 1 from -1 to 1 except 0 and every n" }

/-- The heads `rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_three_real_binomials (a := (env "a")) (b := (env "b")) (c := 1) (d := 0) (e := 1) (f := 0) (n := env "n") (p := (env "p")) (q := 0) (r := 0) (t := t) hc.2 (.inr (.inl one_pos)) (.inr (.inl one_pos)) h.2.1 h.2.2 (.inl (by simp)) (.inl (by simp))
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h1, hw.1⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)))]) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSmallExponents_holds_real : rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hm hn => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) (L.pow.defined_of_eq_add_int 1 hm (by push_cast; ring)) (by rwa [show (env "m" + 1) * (env "n" * (env "m" + 1)⁻¹) = env "n" by field_simp])

theorem rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `b = 0`, and 1 for everything else. -/
def rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "b" then 0 else 1

/-- Over ℂ at `b = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^(m + 1)` is `-1`, and the new integrand contains `(-1)^(1/2)`, which has none. -/
theorem rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> norm_num [rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    simp [rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSquareSample, k0, k1, k2, k4, k5]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_01_03_02Rule083XPowerTimesBinomialPowerSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I (1 + 1)) (1 + 1)⁻¹ := by simp only [h]
    rw [one_add_one_eq_two] at h2
    exact not_powDefined_I_sq h2

/-- The rule for an integrand that may leave points out, where `y^s = x^((m + 1) s)` for `y = x^(m + 1)` and the exponent `s` of the new integrand. -/
theorem rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "m" + 1) ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m") → P.powDefined v (env "n") →
      IsPowerOfPowerAt P (env "m" + 1) (env "n" * (env "m" + 1)⁻¹) v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.app2 .add (.var "m") (.int 1)) (.int 0) :: cs) F' rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution.result rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a1" = a1, env "b1" = b1, env "n" = n, env "p" = p, env "a2" = a2, env "b2" = b2 at hc hs hF ⊢
  obtain ⟨n0, -⟩ := hc
  refine ⟨(m + 1)⁻¹, fun v => (m + 1) * P.pow v (m + 1 - 1), ?_⟩
  filter_upwards [hF] with v hv
  have hm : P.powDefined v m := by simp only [hv]
  have hn : P.powDefined v n := by simp only [hv]
  have h := hs n0 v hv.2 hm hn
  have w1 : P.powDefined v (m + 1) := L.pow.defined_of_eq_add_int 1 hm (by push_cast; ring)
  have e0 : (m + 1) * (n * (m + 1)⁻¹) = n := by field_simp
  have k1 := h.defined
  have k3 := h.eq.trans (congrArg (P.pow v) e0)
  have em : m + 1 - 1 = m := by ring
  refine ⟨⟨by simp only [w1], L.pow.hasStrictDerivAt w1, mul_ne_zero n0 (by rw [em]; exact L.alg.ne_zero _ _ hm)⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [hv, k1, k3, n0, not_false_eq_true, or_true, and_self]
  · simp only [k3, em]
    field_simp

/-- Over ℝ, where `x > 0`: every `m ≠ -1` and every `n`; `n/(m + 1)` need not be an integer. For an exponent that is no integer, one coefficient of its sum must be positive. -/
def rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable : CalculusRule := { rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.int (.var "p")) (.or (.gt (.var "a1") (.int 0)) (.gt (.var "b1") (.int 0))),
    .or (.int (.var "p")) (.or (.gt (.var "a2") (.int 0)) (.gt (.var "b2") (.int 0)))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.2 #84: every m and n where x is positive" }

/-- The heads `rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable_holds_real : rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable, rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨s, hs⟩ := exists_pos_near_of_three_real_binomials (a := (env "a1")) (b := (env "b1")) (c := (env "a2")) (d := (env "b2")) (e := 1) (f := 0) (n := env "n") (p := (env "p")) (q := (env "p")) (r := 0) (t := t) hc.2.1 hc.2.2 (.inr (.inl one_pos)) h.1.2.1 h.1.2.2 h.2.2 (.inl (by simp))
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h1, hw.1⟩, .inl h1, hw.2.1⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "p")) (.or (.gt (.var "a1") (.int 0)) (.gt (.var "b1") (.int 0))), .or (.int (.var "p")) (.or (.gt (.var "a2") (.int 0)) (.gt (.var "b2") (.int 0)))]) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

/-- The values for the counterexample over ℂ: `b1 = 0`, `b2 = 0`, and 1 for everything else. -/
def rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "b1" then 0 else if v = "b2" then 0 else 1

/-- Over ℂ at `b1 = 0`, `b2 = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^(m + 1)` is `-1`, and the new integrand contains `(-1)^(1/2)`, which has none. -/
theorem rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> norm_num [rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable, rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    simp [rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionSquareSample, k0, k1, k2, k4, k5]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_01_03_02Rule084XPowerTimesTwoBinomialPowersSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I (1 + 1)) (1 + 1)⁻¹ := by simp only [h]
    rw [one_add_one_eq_two] at h2
    exact not_powDefined_I_sq h2

end OSR.Rubi
