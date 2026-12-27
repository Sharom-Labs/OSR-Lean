module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules001To022OfXPowerTimesPowersOfBinomialAndTrinomial
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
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
# `x^m (d + e x^n)^q (a + b x^n + c x^(2 n))^p` with `y = x^n` or `y = x^(m + 1)` for every exponent

The rules 1.2.3.4 #11 and #12 of Rubi 4.17.3.0 need an integer `(m + 1)/n`, and #85 and #86 an integer `n/(m + 1)`. Their variants do not:

* `PositiveVariable`: over ℝ, where `x > 0`, for every `n` and `m` with `n ≠ 0` for `y = x^n` and `m ≠ -1` for `y = x^(m + 1)`. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, if the exponent of `y` is real and from -1 to 1.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m") → P.powDefined v (env "n") →
      IsPowerOfPowerAt P (env "n") ((env "m" + 1) * (env "n")⁻¹ + -1 * 1) v) :
    SubstitutionHoldsForAllExponents I P "x" (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")) :: .ne (.var "n") (.int 0) :: cs) F' rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.result rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2.2
  simp only [rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n2" = n2 at hc hs hF ⊢
  obtain ⟨rfl, n0, -⟩ := hc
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

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. For an exponent that is no integer, one coefficient of its sum must be positive. If `p`, `q` and `n/2` are no integers but `n` is one, `a > 0`, or `c > 0` and `e ≥ 0`. -/
def rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution with
  id := rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .or (.int (.var "q")) (.or (.gt (.var "d") (.int 0)) (.gt (.var "e") (.int 0))),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.or (.gt (.var "b") (.int 0)) (.gt (.var "c") (.int 0)))),
    .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.gt (.var "c") (.int 0)))))),
    .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.ge (.var "e") (.int 0))))))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.4 #11: every m and n where x is positive" }

/-- The heads `rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution with
  id := rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.4 #11: every n from -1 to 1 except 0 and every m" }

/-- The heads `rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable, rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution] at hc h ⊢
    read_rule at hc h
    have hq : ∀ v : ℝ, (0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, env "n" = k) → (PowerExtension.realWithHeads E).pow v (2 * env "n") = (v ^ env "n") ^ 2 := fun v h => by
      have hq := (L.alg.mul_int v (env "n") 2 h).2
      rw [show env "n" * ((2 : ℤ) : ℝ) = 2 * env "n" by push_cast; ring] at hq
      exact_mod_cast hq
    have ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, env "n" = k := h.1.2.1
    simp only [hc.1, hq t ht] at h
    have hx : (∃ k : ℤ, env "p" = k) ∨ (∃ k : ℤ, env "q" = k) ∨ (¬∃ k : ℤ, env "n" = k) ∨ (∃ k : ℤ, env "n" * 2⁻¹ = k) ∨ 0 < env "a" ∨ 0 < env "c" ∧ 0 ≤ env "e" := by
      have g1 := hc.2.2.2.2.1
      have g2 := hc.2.2.2.2.2
      have g3 : (0 < env "e" ∨ env "e" = 0) → 0 ≤ env "e" := fun h => h.elim le_of_lt fun h => h.ge
      rcases g1 with h | h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · rcases g2 with k | k | k | k | k | k
        · exact .inl k
        · exact .inr (.inl k)
        · exact .inr (.inr (.inl k))
        · exact .inr (.inr (.inr (.inl k)))
        · exact .inr (.inr (.inr (.inr (.inl k))))
        · exact .inr (.inr (.inr (.inr (.inr ⟨h, g3 k⟩))))
    obtain ⟨s, hs⟩ := exists_pos_near_of_real_binomial_and_quadratic (a := env "a") (b := env "b") (c := env "c") (d := env "d") (e := env "e") (n := env "n") (p := env "p") (q := env "q") (t := t) hc.2.2.1 hc.2.2.2.1 hx ht h.1.2.2 h.2.2
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      simp only [hc.1, hq v (.inl h1)]
      exact ⟨⟨.inl h1, .inl h1, hw.1⟩, ⟨.inl h1, .inl h1⟩, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "q")) (.or (.gt (.var "d") (.int 0)) (.gt (.var "e") (.int 0))), .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.or (.gt (.var "b") (.int 0)) (.gt (.var "c") (.int 0)))), .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.gt (.var "c") (.int 0)))))), .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.ge (.var "e") (.int 0))))))]) (F' := undefinedOnBranchCutsOf rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents_holds_real : rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hm hn => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn (powDefined_mul_ratio_sub_one_real n0 hm hn)

theorem rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `n2 = 4`, `m = 0`, `e = 0`, `b = 0`, `c = 0`, and 1 for everything else. -/
def rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "n2" then 4 else if v = "m" then 0 else if v = "e" then 0 else if v = "b" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n = 2`, `n2 = 4`, `m = 0`, `e = 0`, `b = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable, rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    simp [rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSquareSample, k0, k1, k2, k4, k5]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_02_03_04Rule011XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m") → P.powDefined v (env "n") →
      IsPowerOfPowerAt P (env "n") ((env "m" + 1) * (env "n")⁻¹ + -1 * 1) v) :
    SubstitutionHoldsForAllExponents I P "x" (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")) :: .ne (.var "n") (.int 0) :: cs) F' rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution.result rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2.2
  simp only [rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "p" = p, env "n2" = n2 at hc hs hF ⊢
  obtain ⟨rfl, n0, -⟩ := hc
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

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. For a `q` that is no integer, `d` or `e` must be positive. If `p`, `q` and `n/2` are no integers but `n` is one, `a > 0`, or `c > 0` and `e ≥ 0`. -/
def rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable : CalculusRule := { rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution.id ++ "PositiveVariable"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .or (.int (.var "q")) (.or (.gt (.var "d") (.int 0)) (.gt (.var "e") (.int 0))),
    .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.gt (.var "c") (.int 0)))))),
    .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.ge (.var "e") (.int 0))))))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.4 #12: every m and n where x is positive" }

/-- The heads `rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSmallExponents : CalculusRule := { rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution.id ++ "SmallExponents"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.4 #12: every n from -1 to 1 except 0 and every m" }

/-- The heads `rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable_holds_real : rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable, rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution] at hc h ⊢
    read_rule at hc h
    have hq : ∀ v : ℝ, (0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, env "n" = k) → (PowerExtension.realWithHeads E).pow v (2 * env "n") = (v ^ env "n") ^ 2 := fun v h => by
      have hq := (L.alg.mul_int v (env "n") 2 h).2
      rw [show env "n" * ((2 : ℤ) : ℝ) = 2 * env "n" by push_cast; ring] at hq
      exact_mod_cast hq
    have ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, env "n" = k := h.1.2.1
    simp only [hc.1, hq t ht] at h
    have hx : (∃ k : ℤ, env "p" = k) ∨ (∃ k : ℤ, env "q" = k) ∨ (¬∃ k : ℤ, env "n" = k) ∨ (∃ k : ℤ, env "n" * 2⁻¹ = k) ∨ 0 < env "a" ∨ 0 < env "c" ∧ 0 ≤ env "e" := by
      have g1 := hc.2.2.2.1
      have g2 := hc.2.2.2.2
      have g3 : (0 < env "e" ∨ env "e" = 0) → 0 ≤ env "e" := fun h => h.elim le_of_lt fun h => h.ge
      rcases g1 with h | h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · rcases g2 with k | k | k | k | k | k
        · exact .inl k
        · exact .inr (.inl k)
        · exact .inr (.inr (.inl k))
        · exact .inr (.inr (.inr (.inl k)))
        · exact .inr (.inr (.inr (.inr (.inl k))))
        · exact .inr (.inr (.inr (.inr (.inr ⟨h, g3 k⟩))))
    have hp : (∃ k : ℤ, env "p" = k) ∨ 0 < env "a" ∨ 0 < (0 : ℝ) ∨ 0 < env "c" := by
      rcases h.2.2 with h | h
      · by_contra hh
        push Not at hh
        nlinarith [mul_nonneg (neg_nonneg.2 hh.2.2.2) (sq_nonneg (t ^ env "n")), hh.2.1, show 0 < env "a" + env "c" * (t ^ env "n") ^ 2 from h]
      · exact .inl h.2
    obtain ⟨s, hs⟩ := exists_pos_near_of_real_binomial_and_quadratic (a := env "a") (b := 0) (c := env "c") (d := env "d") (e := env "e") (n := env "n") (p := env "p") (q := env "q") (t := t) hc.2.2.1 hp hx ht h.1.2.2
      (by
        have h3 : 0 < env "a" + env "c" * (t ^ env "n") ^ 2 ∨ env "a" + env "c" * (t ^ env "n") ^ 2 ≠ 0 ∧ ∃ k : ℤ, env "p" = k := h.2.2
        simpa only [zero_mul, add_zero] using h3)
    simp only [zero_mul, add_zero] at hs
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      simp only [hc.1, hq v (.inl h1)]
      exact ⟨⟨.inl h1, .inl h1, hw.1⟩, .inl h1, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "q")) (.or (.gt (.var "d") (.int 0)) (.gt (.var "e") (.int 0))), .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.gt (.var "c") (.int 0)))))), .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.ge (.var "e") (.int 0))))))]) (F' := undefinedOnBranchCutsOf rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSmallExponents_holds_real : rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hm hn => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn (powDefined_mul_ratio_sub_one_real n0 hm hn)

theorem rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSmallExponents_holds_complex : rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `n2 = 4`, `m = 0`, `e = 0`, `c = 0`, and 1 for everything else. -/
def rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "n2" then 4 else if v = "m" then 0 else if v = "e" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n = 2`, `n2 = 4`, `m = 0`, `e = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> norm_num [rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable, rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    simp [rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSquareSample, k0, k1, k2, k4, k5]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_02_03_04Rule012XPowerTimesTwoBinomialPowersSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^((m + 1) s)` for `y = x^(m + 1)` and the exponent `s` of the new integrand. -/
theorem rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "m" + 1) ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m") → P.powDefined v (env "n") →
      IsPowerOfPowerAt P (env "m" + 1) (env "n" * (env "m" + 1)⁻¹) v) :
    SubstitutionHoldsForAllExponents I P "x" (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")) :: .ne (.app2 .add (.var "m") (.int 1)) (.int 0) :: cs) F' rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.result rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2.2
  simp only [rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n2" = n2 at hc hs hF ⊢
  obtain ⟨rfl, n0, -⟩ := hc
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
  · simp only [hv, k1, k3, hq2, n0, not_false_eq_true, or_true, and_self]
  · simp only [k3, hq2.2, em]
    field_simp

/-- Over ℝ, where `x > 0`: every `m ≠ -1` and every `n`; `n/(m + 1)` need not be an integer. For an exponent that is no integer, one coefficient of its sum must be positive. If `p`, `q` and `n/2` are no integers but `n` is one, `a > 0`, or `c > 0` and `e ≥ 0`. -/
def rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution with
  id := rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.int (.var "q")) (.or (.gt (.var "d") (.int 0)) (.gt (.var "e") (.int 0))),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.or (.gt (.var "b") (.int 0)) (.gt (.var "c") (.int 0)))),
    .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.gt (.var "c") (.int 0)))))),
    .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.ge (.var "e") (.int 0))))))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.4 #85: every m and n where x is positive" }

/-- The heads `rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `m + 1` from -1 to 1 except 0, and every `n`; `n/(m + 1)` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution with
  id := rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ge (.app2 .add (.var "m") (.int 1)) (.int (-1)),
    .ge (.int 1) (.app2 .add (.var "m") (.int 1))]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.4 #85: every m + 1 from -1 to 1 except 0 and every n" }

/-- The heads `rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable, rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution] at hc h ⊢
    read_rule at hc h
    have hq : ∀ v : ℝ, (0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, env "n" = k) → (PowerExtension.realWithHeads E).pow v (2 * env "n") = (v ^ env "n") ^ 2 := fun v h => by
      have hq := (L.alg.mul_int v (env "n") 2 h).2
      rw [show env "n" * ((2 : ℤ) : ℝ) = 2 * env "n" by push_cast; ring] at hq
      exact_mod_cast hq
    have ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, env "n" = k := h.1.2.1
    simp only [hc.1, hq t ht] at h
    have hx : (∃ k : ℤ, env "p" = k) ∨ (∃ k : ℤ, env "q" = k) ∨ (¬∃ k : ℤ, env "n" = k) ∨ (∃ k : ℤ, env "n" * 2⁻¹ = k) ∨ 0 < env "a" ∨ 0 < env "c" ∧ 0 ≤ env "e" := by
      have g1 := hc.2.2.2.2.1
      have g2 := hc.2.2.2.2.2
      have g3 : (0 < env "e" ∨ env "e" = 0) → 0 ≤ env "e" := fun h => h.elim le_of_lt fun h => h.ge
      rcases g1 with h | h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · rcases g2 with k | k | k | k | k | k
        · exact .inl k
        · exact .inr (.inl k)
        · exact .inr (.inr (.inl k))
        · exact .inr (.inr (.inr (.inl k)))
        · exact .inr (.inr (.inr (.inr (.inl k))))
        · exact .inr (.inr (.inr (.inr (.inr ⟨h, g3 k⟩))))
    obtain ⟨s, hs⟩ := exists_pos_near_of_real_binomial_and_quadratic (a := env "a") (b := env "b") (c := env "c") (d := env "d") (e := env "e") (n := env "n") (p := env "p") (q := env "q") (t := t) hc.2.2.1 hc.2.2.2.1 hx ht h.1.2.2 h.2.2
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      simp only [hc.1, hq v (.inl h1)]
      exact ⟨⟨.inl h1, .inl h1, hw.1⟩, ⟨.inl h1, .inl h1⟩, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "q")) (.or (.gt (.var "d") (.int 0)) (.gt (.var "e") (.int 0))), .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.or (.gt (.var "b") (.int 0)) (.gt (.var "c") (.int 0)))), .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.gt (.var "c") (.int 0)))))), .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.ge (.var "e") (.int 0))))))]) (F' := undefinedOnBranchCutsOf rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents_holds_real : rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hm hn => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) (L.pow.defined_of_eq_add_int 1 hm (by push_cast; ring)) (by rwa [show (env "m" + 1) * (env "n" * (env "m" + 1)⁻¹) = env "n" by field_simp])

theorem rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (F' := undefinedOnBranchCutsOf rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n2 = 2`, `e = 0`, `b = 0`, `c = 0`, and 1 for everything else. -/
def rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n2" then 2 else if v = "e" then 0 else if v = "b" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n2 = 2`, `e = 0`, `b = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^(m + 1)` is `-1`, and the new integrand contains `(-1)^(1/2)`, which has none. -/
theorem rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionPositiveVariable, rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    simp [rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSquareSample, k0, k1, k2, k4, k5]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I (1 + 1)) (1 + 1)⁻¹ := by simp only [h]
    rw [one_add_one_eq_two] at h2
    exact not_powDefined_I_sq h2

/-- The rule for an integrand that may leave points out, where `y^s = x^((m + 1) s)` for `y = x^(m + 1)` and the exponent `s` of the new integrand. -/
theorem rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "m" + 1) ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "m") → P.powDefined v (env "n") →
      IsPowerOfPowerAt P (env "m" + 1) (env "n" * (env "m" + 1)⁻¹) v) :
    SubstitutionHoldsForAllExponents I P "x" (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")) :: .ne (.app2 .add (.var "m") (.int 1)) (.int 0) :: cs) F' rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.result rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2.2
  simp only [rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "p" = p, env "n2" = n2 at hc hs hF ⊢
  obtain ⟨rfl, n0, -⟩ := hc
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
  · simp only [hv, k1, k3, hq2, n0, not_false_eq_true, or_true, and_self]
  · simp only [k3, hq2.2, em]
    field_simp

/-- Over ℝ, where `x > 0`: every `m ≠ -1` and every `n`; `n/(m + 1)` need not be an integer. For a `q` that is no integer, `d` or `e` must be positive. If `p`, `q` and `n/2` are no integers but `n` is one, `a > 0`, or `c > 0` and `e ≥ 0`. -/
def rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable : CalculusRule := { rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.id ++ "PositiveVariable"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .or (.int (.var "q")) (.or (.gt (.var "d") (.int 0)) (.gt (.var "e") (.int 0))),
    .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.gt (.var "c") (.int 0)))))),
    .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.ge (.var "e") (.int 0))))))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.4 #86: every m and n where x is positive" }

/-- The heads `rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `m + 1` from -1 to 1 except 0, and every `n`; `n/(m + 1)` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSmallExponents : CalculusRule := { rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution with
  id := rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.id ++ "SmallExponents"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ge (.app2 .add (.var "m") (.int 1)) (.int (-1)),
    .ge (.int 1) (.app2 .add (.var "m") (.int 1))]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.2.3.4 #86: every m + 1 from -1 to 1 except 0 and every n" }

/-- The heads `rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable_holds_real : rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable, rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution] at hc h ⊢
    read_rule at hc h
    have hq : ∀ v : ℝ, (0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, env "n" = k) → (PowerExtension.realWithHeads E).pow v (2 * env "n") = (v ^ env "n") ^ 2 := fun v h => by
      have hq := (L.alg.mul_int v (env "n") 2 h).2
      rw [show env "n" * ((2 : ℤ) : ℝ) = 2 * env "n" by push_cast; ring] at hq
      exact_mod_cast hq
    have ht : 0 < t ∨ t ≠ 0 ∧ ∃ k : ℤ, env "n" = k := h.1.2.1
    simp only [hc.1, hq t ht] at h
    have hx : (∃ k : ℤ, env "p" = k) ∨ (∃ k : ℤ, env "q" = k) ∨ (¬∃ k : ℤ, env "n" = k) ∨ (∃ k : ℤ, env "n" * 2⁻¹ = k) ∨ 0 < env "a" ∨ 0 < env "c" ∧ 0 ≤ env "e" := by
      have g1 := hc.2.2.2.1
      have g2 := hc.2.2.2.2
      have g3 : (0 < env "e" ∨ env "e" = 0) → 0 ≤ env "e" := fun h => h.elim le_of_lt fun h => h.ge
      rcases g1 with h | h | h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr (.inl h))))
      · rcases g2 with k | k | k | k | k | k
        · exact .inl k
        · exact .inr (.inl k)
        · exact .inr (.inr (.inl k))
        · exact .inr (.inr (.inr (.inl k)))
        · exact .inr (.inr (.inr (.inr (.inl k))))
        · exact .inr (.inr (.inr (.inr (.inr ⟨h, g3 k⟩))))
    have hp : (∃ k : ℤ, env "p" = k) ∨ 0 < env "a" ∨ 0 < (0 : ℝ) ∨ 0 < env "c" := by
      rcases h.2.2 with h | h
      · by_contra hh
        push Not at hh
        nlinarith [mul_nonneg (neg_nonneg.2 hh.2.2.2) (sq_nonneg (t ^ env "n")), hh.2.1, show 0 < env "a" + env "c" * (t ^ env "n") ^ 2 from h]
      · exact .inl h.2
    obtain ⟨s, hs⟩ := exists_pos_near_of_real_binomial_and_quadratic (a := env "a") (b := 0) (c := env "c") (d := env "d") (e := env "e") (n := env "n") (p := env "p") (q := env "q") (t := t) hc.2.2.1 hp hx ht h.1.2.2
      (by
        have h3 : 0 < env "a" + env "c" * (t ^ env "n") ^ 2 ∨ env "a" + env "c" * (t ^ env "n") ^ 2 ≠ 0 ∧ ∃ k : ℤ, env "p" = k := h.2.2
        simpa only [zero_mul, add_zero] using h3)
    simp only [zero_mul, add_zero] at hs
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      simp only [hc.1, hq v (.inl h1)]
      exact ⟨⟨.inl h1, .inl h1, hw.1⟩, .inl h1, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power L (cs := [.or (.int (.var "q")) (.or (.gt (.var "d") (.int 0)) (.gt (.var "e") (.int 0))), .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.gt (.var "c") (.int 0)))))), .or (.int (.var "p")) (.or (.int (.var "q")) (.or (.nint (.var "n")) (.or (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.or (.gt (.var "a") (.int 0)) (.ge (.var "e") (.int 0))))))]) (F' := undefinedOnBranchCutsOf rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSmallExponents_holds_real : rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hm hn => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) (L.pow.defined_of_eq_add_int 1 hm (by push_cast; ring)) (by rwa [show (env "m" + 1) * (env "n" * (env "m" + 1)⁻¹) = env "n" by field_simp])

theorem rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSmallExponents_holds_complex : rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution_holds_of_power_of_power L (cs := [.ge (.app2 .add (.var "m") (.int 1)) (.int (-1)), .ge (.int 1) (.app2 .add (.var "m") (.int 1))]) (F' := undefinedOnBranchCutsOf rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n2 = 2`, `e = 0`, `c = 0`, and 1 for everything else. -/
def rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n2" then 2 else if v = "e" then 0 else if v = "c" then 0 else 1

/-- Over ℂ at `n2 = 2`, `e = 0`, `c = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^(m + 1)` is `-1`, and the new integrand contains `(-1)^(1/2)`, which has none. -/
theorem rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> norm_num [rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionPositiveVariable, rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k4 := k 4
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2 k4
    simp [rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSquareSample, k0, k1, k2, k4, k5]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I (1 + 1)) (1 + 1)⁻¹ := by simp only [h]
    rw [one_add_one_eq_two] at h2
    exact not_powDefined_I_sq h2

end OSR.Rubi
