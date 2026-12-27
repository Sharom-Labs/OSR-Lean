module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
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
# `x^m (d + e x^r)^q (a + b ln(c x^n))^p` with `y = x^n` for every exponent

The rule 3.1.4 #28 of Rubi 4.17.3.0 needs an integer `(m + 1)/n`. Its variants do not:

* `PositiveVariable`: over ℝ, where `x > 0`, for every `m` and every `n ≠ 0`. It needs `c > 0`, and for a `q` that is no integer `d > 0` and `e ≥ 0`. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, if the exponent of `y` is real and from -1 to 1. Nothing is asked of the other parameters.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v ((env "n") * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.result rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.integrals rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at hc hs hF ⊢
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
  have hr : P.powDefined v r := by simp only [hv]
  have er : n * (r * n⁻¹) = r := by field_simp
  have kr := hs n0 v hv.2 hK (r * n⁻¹) (er.symm ▸ hr)
  have kr3 := kr.eq.trans (congrArg (P.pow v) er)
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq_add_int (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  have k3 : P.pow v m = P.pow (P.pow v n) ((m + 1) * n⁻¹ + -1 * 1) * P.pow v (n - 1) := by
    rw [h.eq, ← (L.alg.add _ _ _ h.base w1).2]; congr 1; field_simp; ring
  have k1 := h.defined
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [hv, k1, kr.defined, kr3, n0, not_false_eq_true, or_true, and_self]
  · rw [k3]
    simp only [kr3]
    field_simp

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. `c` must be positive, and for a `q` that is no integer `d > 0` and `e ≥ 0`. -/
def rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionPositiveVariable : CalculusRule := { rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution with
  id := rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .gt (.var "c") (.int 0),
    .or (.int (.var "q")) (.gt (.var "d") (.int 0)),
    .or (.int (.var "q")) (.ge (.var "e") (.int 0))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 3.1.4 #28: every m and n where x is positive" }

/-- The heads `rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSmallExponents : CalculusRule := { rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution with
  id := rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 3.1.4 #28: every n from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionPositiveVariable_holds_real : rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionPositiveVariable, rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution] at hc h ⊢
    read_rule at hc h
    obtain ⟨z, z0, hz⟩ := exists_pos_log (a := env "a") (b := env "b") (c := env "c") (p := env "p") (y := t ^ env "n") hc.2.1 h.2.2
    obtain ⟨s, hs⟩ := exists_pos_near_with_real_binomial (n := env "n") (s := env "r") (r := env "q") (f := env "d") (g := env "e") (t := t) hc.1
      (G := fun y => 0 < env "c" * y ∧ (0 < env "a" + env "b" * Real.log (env "c" * y) ∨ env "a" + env "b" * Real.log (env "c" * y) ≠ 0 ∧ ∃ k : ℤ, env "p" = k))
      (fun _ h => eventually_real_log h) ⟨z, z0, hz⟩ hc.2.2.1 (hc.2.2.2.imp id fun h => h.elim le_of_lt fun h => h.ge) h.1.2.2
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h1, hw.1⟩, ⟨.inl h1, hw.2.1⟩, hw.2.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_power_of_power L (cs := [.gt (.var "c") (.int 0), .or (.int (.var "q")) (.gt (.var "d") (.int 0)), .or (.int (.var "q")) (.ge (.var "e") (.int 0))]) (F' := undefinedOnBranchCutsOf rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSmallExponents_holds_real : rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSmallExponents_holds_complex : rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, `b = 0`, `e = 0`, and 1 for everything else. -/
def rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "m" then 0 else if v = "b" then 0 else if v = "e" then 0 else 1

/-- Over ℂ at `n = 2`, `m = 0`, `b = 0`, `e = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    have l1 : (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).lt 0 1 := ⟨by simp, by simp, by simp⟩
    rcases hk with rfl | rfl | rfl | rfl <;> norm_num [rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, l1]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionPositiveVariable, rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    have k6 : v ^ (2 : ℂ) ≠ 0 := by simpa only [Complex.cpow_ofNat] using pow_ne_zero 2 hv
    have k7 : ∀ z : ℂ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow v z = v ^ z := fun _ => rfl
    have k8 : ∀ z : ℂ, (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
    simp [rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSquareSample, k0, k1, k2, k5, k6, k7, k8, hv]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

end OSR.Rubi
