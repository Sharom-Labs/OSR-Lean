module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowerOfPower
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.PositivePointsOfFunctions
import OSR.Toolkit.PositivePointsOfInverseFunctions
import OSR.Toolkit.PowerVariable
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.SubstitutionDomain

/-!
# `x^m (f + g x^s)^r (a + b ln(c (d + e x^n)^p))^q` with `y = x^n` for every exponent

The rules 3.4 #9 and #30 of Rubi 4.17.3.0 need an integer `(m + 1)/n`. Their variants do not:

* `PositiveVariable`: over ℝ, where `x > 0`, for every `m` and every `n ≠ 0`. It needs `c > 0`, `d > 0` or `e > 0`, and conditions for a `q` or `r` that is no integer. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, if the exponent of `y` is real and from -1 to 1. Nothing is asked of the other parameters.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v ((env "n") * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.result rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.integrals rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env "q" = q at hc hs hF ⊢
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

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. `c` must be positive, and `d` or `e`. For a `q` that is no integer, `a + b ln(c d^p)` or `e b p` must be positive. -/
def rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution with
  id := rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .gt (.var "c") (.int 0),
    .or (.gt (.var "d") (.int 0)) (.gt (.var "e") (.int 0)),
    .or (.int (.var "q")) (.or (.gt (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "d") (.var "p")))))) (.int 0)) (.gt (.app2 .mul (.app2 .mul (.var "e") (.var "b")) (.var "p")) (.int 0)))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 3.4 #9: every m and n where x is positive" }

/-- The heads `rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution with
  id := rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 3.4 #9: every n from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable_holds_real : rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.heads .real := by
  refine holdsForAllExponentsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable, rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution] at hc h ⊢
    read_rule at hc h
    have h3 : LogOfPowerDefined (env "a") (env "b") (env "c") (env "d") (env "e") (env "p") (env "q") (t ^ env "n") := ⟨⟨h.2.1.1.2, h.2.1.2⟩, h.2.2⟩
    obtain ⟨s, hs⟩ := exists_pos_near_of_value_of_rpow (n := env "n") (t := t) h3 fun y hy => (exists_pos_log_of_power hc.2.1 hc.2.2.1 hc.2.2.2 hy).imp fun _ h => ⟨h.1, h.2.eventually⟩
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, ⟨⟨.inl h1, hw.1.1⟩, hw.1.2⟩, hw.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_power_of_power L (cs := [.gt (.var "c") (.int 0), .or (.gt (.var "d") (.int 0)) (.gt (.var "e") (.int 0)), .or (.int (.var "q")) (.or (.gt (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "d") (.var "p")))))) (.int 0)) (.gt (.app2 .mul (.app2 .mul (.var "e") (.var "b")) (.var "p")) (.int 0)))]) (F' := undefinedOnBranchCutsOf rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents_holds_real : rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents_holds_complex : rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, `b = 0`, `e = 0`, and 1 for everything else. -/
def rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "m" then 0 else if v = "b" then 0 else if v = "e" then 0 else 1

/-- Over ℂ at `n = 2`, `m = 0`, `b = 0`, `e = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    have l1 : (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).lt 0 1 := ⟨by simp, by simp, by simp⟩
    rcases hk with rfl | rfl | rfl | rfl <;> norm_num [rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, l1]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable, rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    have k8 : ∀ z : ℂ, (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
    have k9 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow 1 1 = 1 := show (1 : ℂ) ^ (1 : ℂ) = 1 from Complex.one_cpow 1
    simp [rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample, k0, k1, k2, k5, k8, k9]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

theorem rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable_not_holds_with_principal_values : ¬rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.HoldsWithPrincipalValuesWithHeads rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine new_integrand_defined_at (x := "x") (E := functionsEqualOne ℂ) h ⟨rfl, rfl, rfl⟩ rfl rfl (by simp [HeadInterpretation.Admits, rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.heads]) rfl rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample (by constants_off_cuts [rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable, rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample, rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution]) Complex.I (fun k hk => ?_) ?_ (fun h => ?_)
  · simp only [rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    have l1 : (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).lt 0 1 := ⟨by simp, by simp, by simp⟩
    rcases hk with rfl | rfl | rfl | rfl <;> norm_num [rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, l1]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable, rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    have k8 : ∀ z : ℂ, (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
    have k9 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow 1 1 = 1 := show (1 : ℂ) ^ (1 : ℂ) = 1 from Complex.one_cpow 1
    simp [rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample, k0, k1, k2, k5, k8, k9]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

/-- The rule for an integrand that may leave points out, where `y^s = x^(n s)` for `y = x^n` and the exponent `s` of the new integrand. -/
theorem rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_power_of_power {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop) (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (env "n") ≠ 0 → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "n") → ∀ s, P.powDefined v ((env "n") * s) → IsPowerOfPowerAt P (env "n") s v) :
    SubstitutionHoldsForAllExponents I P "x" (.ne (.var "n") (.int 0) :: cs) F' rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.result rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.integrals rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor Q (by decide) hF' hv fun env hc t hF => ?_
  have hs := hs env hc.2
  simp only [rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution] at hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "f" = f, env "g" = g, env "s" = s, env "r" = r, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p, env "q" = q at hc hs hF ⊢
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
  have hs0 : P.powDefined v s := by simp only [hv]
  have es : n * (s * n⁻¹) = s := by field_simp
  have ks := hs n0 v hv.2 hK (s * n⁻¹) (es.symm ▸ hs0)
  have ks3 := ks.eq.trans (congrArg (P.pow v) es)
  have w1 : P.powDefined v (n - 1) := L.pow.defined_of_eq_add_int (-1) hn (by push_cast; ring)
  have w0 := L.alg.ne_zero _ _ w1
  have k3 : P.pow v m = P.pow (P.pow v n) ((m + 1) * n⁻¹ + -1 * 1) * P.pow v (n - 1) := by
    rw [h.eq, ← (L.alg.add _ _ _ h.base w1).2]; congr 1; field_simp; ring
  have k1 := h.defined
  refine ⟨⟨by simp only [hn], L.pow.hasStrictDerivAt hn, mul_ne_zero n0 w0⟩, ?_, ?_, ?_⟩
  · simp only [n0, one_mul, not_false_eq_true, or_true, true_or, true_and, and_self]
  · simp only [hv, k1, ks.defined, ks3, n0, not_false_eq_true, or_true, and_self]
  · rw [k3]
    simp only [ks3]
    field_simp

/-- Over ℝ, where `x > 0`: every `n ≠ 0` and every `m`; `(m + 1)/n` need not be an integer. `c` must be positive, and `d` or `e`. For a `q` that is no integer, `a + b ln(c d^p)` or `e b p` must be positive. For an `r` that is no integer, `f > 0` and `g ≥ 0`. -/
def rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution with
  id := rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .gt (.var "c") (.int 0),
    .or (.gt (.var "d") (.int 0)) (.gt (.var "e") (.int 0)),
    .or (.int (.var "q")) (.or (.gt (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "d") (.var "p")))))) (.int 0)) (.gt (.app2 .mul (.app2 .mul (.var "e") (.var "b")) (.var "p")) (.int 0))),
    .or (.int (.var "r")) (.gt (.var "f") (.int 0)),
    .or (.int (.var "r")) (.ge (.var "g") (.int 0))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 3.4 #30: every m and n where x is positive" }

/-- The heads `rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- For every real `n` from -1 to 1 except 0, and every `m`; `(m + 1)/n` need not be an integer. Over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution with
  id := rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 3.4 #30: every n from -1 to 1 except 0 off the negative real axis" }

/-- The heads `rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable_holds_real : rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.heads .real := by
  refine holdsForAllExponentsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable, rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution] at hc h ⊢
    read_rule at hc h
    have h3 : LogOfPowerDefined (env "a") (env "b") (env "c") (env "d") (env "e") (env "p") (env "q") (t ^ env "n") := ⟨⟨h.2.1.1.2, h.2.1.2⟩, h.2.2⟩
    obtain ⟨s, hs⟩ := exists_pos_near_with_real_binomial (n := env "n") (s := env "s") (r := env "r") (f := env "f") (g := env "g") (t := t) hc.1
      (fun _ h => LogOfPowerDefined.eventually h) (exists_pos_log_of_power hc.2.1 hc.2.2.1 hc.2.2.2.1 h3) hc.2.2.2.2.1 (hc.2.2.2.2.2.imp id fun h => h.elim le_of_lt fun h => h.ge) h.1.2.2
    refine ⟨s, hs.mono fun v ⟨h1, hw⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h1, hw.1⟩, ⟨⟨.inl h1, hw.2.1.1⟩, hw.2.1.2⟩, hw.2.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_power_of_power L (cs := [.gt (.var "c") (.int 0), .or (.gt (.var "d") (.int 0)) (.gt (.var "e") (.int 0)), .or (.int (.var "q")) (.or (.gt (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "d") (.var "p")))))) (.int 0)) (.gt (.app2 .mul (.app2 .mul (.var "e") (.var "b")) (.var "p")) (.int 0))), .or (.int (.var "r")) (.gt (.var "f") (.int 0)), .or (.int (.var "r")) (.ge (.var "g") (.int 0))]) (F' := undefinedOnBranchCutsOf rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ s _ => isPowerOfPowerAt_real (by simpa using hw)
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1

theorem rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents_holds_real : rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc n0 v _ hn s hs' => ?_
  read_rule at hc
  exact isPowerOfPowerAt_real_of_small_exponent n0 (hc.1.elim le_of_lt fun h => h.ge) (hc.2.elim le_of_lt fun h => h.ge) hn hs'

theorem rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents_holds_complex : rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_power_of_power L (cs := [.ge (.var "n") (.int (-1)), .ge (.int 1) (.var "n")]) (F' := undefinedOnBranchCutsOf rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc n0 v hw _ _ _ => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · read_rule at hc
      exact isPowerOfPowerAt_complex_of_conditions (by simpa using hw) hc.1 hc.2

/-- The values for the counterexample over ℂ: `n = 2`, `m = 0`, `b = 0`, `e = 0`, `g = 0`, and 1 for everything else. -/
def rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample : String → ℂ := fun v =>
  if v = "n" then 2 else if v = "m" then 0 else if v = "b" then 0 else if v = "e" then 0 else if v = "g" then 0 else 1

/-- Over ℂ at `n = 2`, `m = 0`, `b = 0`, `e = 0`, `g = 0`, all other parameters 1 and `x = i`: the integrand has a value, but `y = x^n` is `-1`, and the new integrand contains `(-1)^(-1/2)`, which has none. -/
theorem rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined (x := "x") rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample Complex.I (fun k hk => ?_) ?_ (fun h => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    have l1 : (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).lt 0 1 := ⟨by simp, by simp, by simp⟩
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, l1]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable, rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    have k8 : ∀ z : ℂ, (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
    have k9 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow 1 1 = 1 := show (1 : ℂ) ^ (1 : ℂ) = 1 from Complex.one_cpow 1
    simp [rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample, k0, k1, k2, k5, k8, k9]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

theorem rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable_not_holds_with_principal_values : ¬rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.HoldsWithPrincipalValuesWithHeads rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  have L := InterpretationLaws.complexWithHeads (functionsEqualOne ℂ)
  refine new_integrand_defined_at (x := "x") (E := functionsEqualOne ℂ) h ⟨rfl, rfl, rfl⟩ rfl rfl (by simp [HeadInterpretation.Admits, rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable.heads]) rfl rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample (by constants_off_cuts [rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable, rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample, rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution]) Complex.I (fun k hk => ?_) ?_ (fun h => ?_)
  · simp only [rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    have l1 : (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).lt 0 1 := ⟨by simp, by simp, by simp⟩
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, l1]
  · filter_upwards [isOpen_ne.mem_nhds Complex.I_ne_zero] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionPositiveVariable, rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution]
    read_rule
    have k : ∀ j : ℤ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined v j := fun j => .inr ⟨hv, j, rfl⟩
    have k0 := k 0
    have k1 := k 1
    have k2 := k 2
    have k5 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined 1 1 := .inr ⟨one_ne_zero, 1, by simp⟩
    push_cast at k0 k1 k2
    have k8 : ∀ z : ℂ, (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
    have k9 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow 1 1 = 1 := show (1 : ℂ) ^ (1 : ℂ) = 1 from Complex.one_cpow 1
    simp [rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample, k0, k1, k2, k5, k8, k9]
  · have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    simp [rubi03_04Rule030XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionSquareSample] at h
    have h2 : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined ((PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow Complex.I 2) (2⁻¹ + -1) := by simp only [h]
    exact not_powDefined_I_sq (L.pow.defined_of_eq_add_int 1 h2 (by norm_num))

end OSR.Rubi
