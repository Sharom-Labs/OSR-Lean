module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules002To112AndUnreleasedRules107To108
public import OSR.Toolkit.RootsOfMonomialPowers
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.SubstitutionDomain

/-!
# `(d x)^m (a + b (c x^q)^n)^p` for every exponent `n`

RUBI's rule 1.1.3.2 #111 substitutes `y = ((c x^q)^n/c^n)^(1/(n q))` for an `n` that is not an integer:
`∫ (d x)^m (a + b (c x^q)^n)^p dx = (x (d x)^m/(y (d y)^m)) ∫ (d y)^m (a + b c^n y^(n q))^p dy`. The variants:

* `WithoutSignChange`: over ℝ with no point left out, for every `n ≠ 0`, unless `n` and `q` are integers and `n q` is odd (and not 1 or -1);
* `PositiveVariable`: over ℝ on `x > 0`, for every `n ≠ 0`;
* `AwayFromBranchCuts`: over ℂ, off the cut of `(c x^q)^n/c^n` and of `d y`, integers `n` included.

RUBI's rule 1.1.3.2 #110 substitutes `y = x^(1/k)` for a fraction `n` with the denominator `k`. `PositiveVariable` is the rule over ℝ on `x > 0`, for every `q`.

Each variant is refuted over the other field.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Over ℝ, no point left out: every `n ≠ 0`, unless `n` and `q` are integers and `n q` is odd (and not 1 or -1). -/
def rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange : CalculusRule := { rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution.id ++ "WithoutSignChange"
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .defined (.pow (.var "c") (.var "n")),
    .or (.or (.nint (.var "n")) (.nint (.var "q"))) (.or (.int (.app2 .mul (.app2 .mul (.var "n") (.var "q")) (.pow (.int 2) (.int (-1))))) (.int (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1))))),
    .or (.int (.var "m")) (.gt (.var "d") (.int 0))]
  description := "Rubi 4.17.3.0 1.1.3.2 #111: every n where the base of y has no sign change" }

/-- The heads `rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange` uses, with their registered meanings. -/
def rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange.heads : List HeadSemantics := []

/-- Over ℝ on `x > 0`: every `n ≠ 0` and `q ≠ 0` for which `c^n` has a value. -/
def rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .defined (.pow (.var "c") (.var "n")),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.int 0))),
    .or (.int (.var "m")) (.gt (.var "d") (.int 0))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.2 #111: every n for x > 0" }

/-- The heads `rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- Over ℂ, off the cut of the base of `y` and of `d y`: `n q` is an integer, or `1/(n q)` is a real number from -1 to 1. -/
def rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts : CalculusRule := { rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution.id ++ "AwayFromBranchCuts"
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .defined (.pow (.var "c") (.var "n")),
    .or (.int (.app2 .mul (.var "n") (.var "q"))) (.ge (.int 1) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))),
    .or (.int (.app2 .mul (.var "n") (.var "q"))) (.ge (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1))) (.int (-1)))]
  offCutComplex := [(.app2 .mul (.var "d") (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1))))),
    (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1))))]
  description := "Rubi 4.17.3.0 1.1.3.2 #111: every n off the cuts" }

/-- The heads `rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange_holds_real : rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.scaled_monomial_times_binomial_power_substitution (cs := rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange.conditions) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc => ?_
  simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange] at hc
  read_rule at hc
  have nq0 := mul_ne_zero hc.1 hc.2.1
  refine ⟨nq0, fun v _ h0 h1 h2 => ?_⟩
  have hM := monomialPowerHasRootAt_real_of_conditions nq0 h1 h2 hc.2.2.1 (hc.2.2.2.1.imp_right (·.imp_right And.right))
  exact ⟨hM, powDefined_mul_root_real h0 (L.alg.ne_zero _ _ hM.root) (fun hv => Real.rpow_pos_of_pos (monomial_power_ratio_pos_of_pos hv hc.2.2.1) _) hc.2.2.2.2⟩

theorem rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads .real := by
  refine holdsForAllExponentsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads]) (fun E env hc ht => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    obtain ⟨t, ht⟩ := ht
    have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution] at hc ht ⊢
    read_rule at hc ht
    obtain ⟨s, -, h⟩ := exists_pos_of_binomial_of_monomial_power hc.2.2.1 hc.2.1 (hc.2.2.2.1.imp_right (·.imp_right And.right)) ht.2.1.2 ht.2.2
    refine ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      refine ⟨?_, ⟨.inl h1, h2⟩, h3⟩
      have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ ht.1)
      exact hc.2.2.2.2.elim (fun h => .inr ⟨mul_ne_zero d0 h1.ne', h⟩) fun h => .inl (mul_pos h h1)
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine L.scaled_monomial_times_binomial_power_substitution (cs := rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable] at hc
      read_rule at hc
      have nq0 := mul_ne_zero hc.1 hc.2.1
      refine ⟨nq0, fun v hw h0 h1 h2 => ?_⟩
      have hv : 0 < v := by simpa using hw
      have hM := monomialPowerHasRootAt_real hc.2.2.1 nq0 (monomial_power_ratio_pos_of_pos hv hc.2.2.1)
      exact ⟨hM, powDefined_mul_root_real h0 (L.alg.ne_zero _ _ hM.root) (fun hv => Real.rpow_pos_of_pos (monomial_power_ratio_pos_of_pos hv hc.2.2.1) _) hc.2.2.2.2⟩

theorem rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts_holds_complex : rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.heads], fun E _ => ⟨?_, ?_⟩⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine BranchCutsAreThin.cons ?_ ?_
    · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
      obtain rfl := List.mem_singleton.1 he
      have hc := L.allConditionsHold_of_conditions hc
      simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts] at hc
      read_rule at hc
      have hF := hF.mono fun v h => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
      simp only [fun ρ e => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).1, fun ρ e => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).2]
      simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution] at hF ⊢
      read_rule at hF ⊢
      have c0 : env "c" ≠ 0 := L.pow.ne_zero _ _ hc.2.2.1
      have K0 := L.alg.ne_zero _ _ hc.2.2.1
      refine ⟨(hF.filter_mono nhdsWithin_le_nhds).mono fun v h => ⟨h.2.1, hc.2.2.1, K0⟩, ?_⟩
      exact (HasNonzeroDerivativeNear.const_mul (((HasNonzeroDerivativeNear.var t).pow hc.2.1 (hF.mono fun v h => h.2.1.1)).const_mul c0 |>.pow hc.1 (hF.mono fun v h => h.2.1.2))
        (inv_ne_zero K0)).congr fun v => mul_comm _ _
    · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
      obtain rfl := List.mem_singleton.1 he
      have hc := L.allConditionsHold_of_conditions hc
      simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts] at hc
      read_rule at hc
      have hF := hF.mono fun v h => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      have hF := hF.mono fun v h => And.intro ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h.1) (h.2 _ (List.mem_singleton_self _)).2
      simp only [fun ρ e => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).1, fun ρ e => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).2] at hF ⊢
      simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution] at hF ⊢
      read_rule at hF ⊢
      have nq0 := mul_ne_zero hc.1 hc.2.1
      have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hF.self_of_nhds.1.1)
      have K0 := L.alg.ne_zero _ _ hc.2.2.1
      refine ⟨(hF.filter_mono nhdsWithin_le_nhds).mono fun v h => ⟨⟨h.1.2.1, hc.2.2.1, K0⟩, nq0, .inr (.inl h.2)⟩, ?_⟩
      refine HasNonzeroDerivativeNear.const_mul ⟨fun v => (PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow (env "c" * (PowerExtension.complexWithHeads E).pow v (env "q")) (env "n") * ((PowerExtension.complexWithHeads E).pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹ * v⁻¹,
        Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_⟩ d0
      filter_upwards [hF] with v h
      exact ⟨(L.hasStrictDerivAt_root_of_monomial_power nq0 h.1.2.1.1 h.1.2.1.2 hc.2.2.1 (.inl h.2)).hasDerivAt, mul_ne_zero (L.alg.ne_zero _ _ (.inl h.2)) (inv_ne_zero (L.pow.ne_zero _ _ h.1.2.1.1))⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine L.scaled_monomial_times_binomial_power_substitution (cs := rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.conditions)
      (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution.body rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.offCutComplex)
      (fun ρ => (ρ "c" * ρ "x" ^ ρ "q") ^ ρ "n" * (ρ "c" ^ ρ "n")⁻¹ ∈ Complex.slitPlane ∧ ρ "d" * ((ρ "c" * ρ "x" ^ ρ "q") ^ ρ "n" * (ρ "c" ^ ρ "n")⁻¹) ^ (ρ "n" * ρ "q")⁻¹ ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      have h2 := (h1.2 (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (by simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts])).2
      have h3 := (h1.2 (.app2 .mul (.var "d") (.pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1))))) (by simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts])).2
      simp only [fun ρ e => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).1] at h2 h3
      read_rule at h2 h3
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, h3⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts] at hc
      read_rule at hc
      have nq0 := mul_ne_zero hc.1 hc.2.1
      refine ⟨nq0, fun v hw h0 h1 h2 => ?_⟩
      simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne] at hw
      exact ⟨monomialPowerHasRootAt_complex hc.2.2.1 nq0 hw.1 (int_or_inverse_real_of_conditions hc.2.2.2.1 hc.2.2.2.2), .inl hw.2⟩

/-- `n = p = b = c = 1`, `d = 1`, with `q` as given; the others are `0`. -/
def rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample {𝕜 : Type} [RCLike 𝕜] (q : 𝕜) : String → 𝕜 := fun s => if s = "q" then q else if s = "c" ∨ s = "n" ∨ s = "p" ∨ s = "b" ∨ s = "d" then 1 else 0

/-- Where `y = (x^q)^(1/q)` has no value for an integer `q`, the rule is wrong. -/
theorem rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample_not_substitution {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hint : ∀ (u : 𝕜) (k : ℤ), u ≠ 0 → P.powDefined u k) {t : 𝕜} {j : ℤ} (t0 : t ≠ 0) (hy : ¬P.powDefined (t ^ j) ((j : 𝕜)⁻¹))
    {cs : List Condition} {G H : Expr} (hc : ∀ k ∈ cs, ConditionHoldsWithPowers I P (rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample (j : 𝕜)) k) :
    ¬SubstitutionHoldsForAllExponents I P "x" cs rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution.body G [("I1", H)] [("I1", rootOfMonomialPower)] := by
  have sq : rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample (j : 𝕜) "q" = j := by simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample]
  have sc : rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample (j : 𝕜) "c" = 1 := by simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample]
  have sn : rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample (j : 𝕜) "n" = 1 := by simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample]
  have sp : rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample (j : 𝕜) "p" = 1 := by simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample]
  have sb : rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample (j : 𝕜) "b" = 1 := by simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample]
  have sa : rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample (j : 𝕜) "a" = 0 := by simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample]
  have sd : rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample (j : 𝕜) "d" = 1 := by simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample]
  have sm : rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample (j : 𝕜) "m" = 0 := by simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample]
  refine not_substitutionHoldsForAllExponents_of_variable_undefined (rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample (j : 𝕜)) t hc ?_ ?_
  · filter_upwards [isOpen_ne.mem_nhds t0] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitution]
    read_rule
    simp only [sq, sc, sn, sp, sb, sa, sd, sm]
    have h1 : P.powDefined v (j : 𝕜) := hint v j hv
    have h2 : P.powDefined (1 * P.pow v (j : 𝕜)) 1 := by simpa using hint _ 1 (mul_ne_zero one_ne_zero (L.alg.ne_zero _ _ h1))
    have h3 : P.powDefined (0 + 1 * P.pow (1 * P.pow v (j : 𝕜)) 1) 1 := by simpa using hint _ 1 (L.alg.ne_zero _ _ h2)
    exact ⟨by simpa using hint _ 0 (mul_ne_zero one_ne_zero hv), ⟨h1, h2⟩, h3⟩
  · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2]
    simp only [rootOfMonomialPower]
    read_rule
    simp only [sq, sc, sn]
    have e1 : ∀ u : 𝕜, P.pow u 1 = u := L.pow.pow_one
    rw [e1, e1, L.pow.pow_int, inv_one, mul_one, one_mul, one_mul]
    exact fun h => h.2.2.elim (fun h => absurd h.1 (by decide)) hy

/-- Over ℂ at `q = 2`, `x = i`: the integrand is `-1`, and `y = (x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange_not_holds_complex : ¬rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange.heads .complex := fun h => by
  refine rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample_not_substitution (InterpretationLaws.complexWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) (j := 2) Complex.I_ne_zero
    (not_powDefined_sqrt_zpow_I _) (fun k hk => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionWithoutSignChange, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
  · exact .inl (by simp)
  · exact .inl (complexWithHeads_two_mul_inv_int _)

/-- Over ℂ at `q = 2`, `x = i`: the integrand is `-1`, and `y = (x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  refine rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample_not_substitution (InterpretationLaws.complexWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) (j := 2) Complex.I_ne_zero
    (not_powDefined_sqrt_zpow_I _) (fun k hk => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  exact .inl (by simp)

/-- Over ℝ at `q = 3`, `x = -1`: the integrand is `-1`, and `y = (x^3)^(1/3)` has no value. -/
theorem rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts_not_holds_real : ¬rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts.heads .real := fun h => by
  refine rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample_not_substitution (InterpretationLaws.realWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) (j := 3) (t := -1) (by norm_num)
    (not_powDefined_cbrt_neg_one _) (fun k hk => ?_) (substitutionHolds_of_nil_real ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_02Rule111XPowerTimesBinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  exact .inl one_pos

/-- Over ℝ on `x > 0`: every `q`. For an even `q` the integrand also has a value for `x < 0`, where `x^(1/k)` has none. -/
def rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .gt (.var "c") (.int 0),
    .or (.int (.var "m")) (.gt (.var "d") (.int 0))]
  offCutReal := [.var "x"]
  description := "RUBI 1.1.3.2 #110: every q for x > 0" }

/-- The heads `rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc ⟨t, ht⟩
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have ht := ht.mono fun v h => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    simp only [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitution] at hc ht ⊢
    read_rule at hc ht
    have h1 := ht.self_of_nhds.2.1
    obtain ⟨ε, e1, h2, e2⟩ := exists_sign_of_pow_pos h1.1 ((mul_pos_iff_of_pos_left hc.2.2.1).1 (h1.2.resolve_right fun h => hc.2.1 h.2))
    have hT : Filter.Tendsto (fun v : ℝ => ε * v) (𝓝 (ε * t)) (𝓝 t) := by
      have h3 : Filter.Tendsto (fun v : ℝ => ε * v) (𝓝 (ε * t)) (𝓝 (ε * (ε * t))) := (show Continuous fun v : ℝ => ε * v by fun_prop).tendsto _
      rwa [← mul_assoc, e1, one_mul] at h3
    refine ⟨ε * t, ?_⟩
    filter_upwards [hT.eventually ht, lt_mem_nhds h2] with v hv v0
    have hv : (PowerExtension.realWithHeads E).powDefined (env "d" * (ε * v)) (env "m") ∧ ((PowerExtension.realWithHeads E).powDefined (ε * v) (env "q") ∧ (PowerExtension.realWithHeads E).powDefined (env "c" * (ε * v) ^ env "q") (env "n")) ∧
      (PowerExtension.realWithHeads E).powDefined (env "a" + env "b" * (env "c" * (ε * v) ^ env "q") ^ env "n") (env "p") := hv
    rw [e2] at hv
    refine (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, fun e he => ?_⟩
    · read_rule
      refine ⟨?_, ⟨.inl v0, hv.2.1.2⟩, hv.2.2⟩
      have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hv.1)
      exact hc.2.2.2.elim (fun h => .inr ⟨mul_ne_zero d0 v0.ne', h⟩) fun h => .inl (mul_pos h v0)
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using v0
  · have L := InterpretationLaws.realWithHeads E
    refine L.root_through_denominator_substitution_with_factor (hE Heads.denominator (by simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads]) _ rfl) (cs := rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable.conditions)
      (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitution.body [.var "x"]) (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable] at hc
      read_rule at hc
      refine ⟨hc.1, fun v hw _ _ => ?_⟩
      have hv : 0 < v := by simpa using hw
      exact ⟨.realWithHeads E (.real hc.2.2.1 hv _), fun k _ => .realWithHeads E (.real hv _)⟩

/-- `q = 2`, `n = 1/2`, `c = b = p = 1`, `d = 1`; the others are `0`. -/
def rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample : String → ℂ := fun s => if s = "q" then 2 else if s = "n" then ((1 / 2 : ℚ) : ℂ) else if s = "c" ∨ s = "b" ∨ s = "p" ∨ s = "d" then 1 else 0

/-- Over ℂ at `q = 2`, `n = 1/2`, `x = -1`: the integrand is `1`, and `x^(1/2)` has no value. -/
theorem rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) := hE Heads.denominator (by simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads]) _ rfl
  refine not_substitutionHoldsForAllExponents_of_variable_undefined rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample (-1) (fun k hk => ?_) ?_
    (not_definedWithPowers_rootThroughDenominator hD (by simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitution, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample]) (by simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitution])) (substitutionHolds_of_admits_complex hE ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨trivial, 1 / 2, by simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample, evalWithPowers]⟩
    · simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
      exact fun k => two_inv_ne_int k
    · simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
    · simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · have h1 : ContinuousAt (fun v : ℂ => v ^ 2) (-1) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0), h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.one_mem_slitPlane]))] with v v0 hv
    have L := InterpretationLaws.complexWithHeads E
    simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitution, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample, DefinedWithPowers, evalWithPowers]
    have e2 : (PowerExtension.complexWithHeads E).pow v 2 = v ^ 2 := Complex.cpow_ofNat v 2
    have h1 : (PowerExtension.complexWithHeads E).powDefined v 2 := .inr ⟨v0, 2, by norm_num⟩
    have h2 : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow v 2) 2⁻¹ := .inl (by rw [e2]; exact hv)
    have h3 : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow v 2) 2⁻¹) 1 :=
      .inr ⟨L.alg.ne_zero _ _ h2, 1, by simp⟩
    exact ⟨.inr ⟨v0, 0, by simp⟩, ⟨h1, h2⟩, h3⟩

theorem rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable_not_holds_with_principal_values : ¬rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable.HoldsWithPrincipalValuesWithHeads rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) := hE Heads.denominator (by simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable.heads]) _ rfl
  refine new_variable_defined_at (x := "x") h ⟨rfl, rfl, rfl⟩ rfl rfl hE rfl rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample (by constants_off_cuts [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitution]) (-1) (fun k hk => ?_) ?_
    (not_definedWithPowers_rootThroughDenominator hD (by simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitution, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample]) (by simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitution]))
  · simp only [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨trivial, 1 / 2, by simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample, evalWithPowers]⟩
    · simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
      exact fun k => two_inv_ne_int k
    · simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
    · simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  · have h1 : ContinuousAt (fun v : ℂ => v ^ 2) (-1) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0), h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.one_mem_slitPlane]))] with v v0 hv
    have L := InterpretationLaws.complexWithHeads E
    simp [rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariable, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitution, rubi01_01_03_02Rule110XPowerTimesBinomialPowerSubstitutionPositiveVariableSample, DefinedWithPowers, evalWithPowers]
    have e2 : (PowerExtension.complexWithHeads E).pow v 2 = v ^ 2 := Complex.cpow_ofNat v 2
    have h1 : (PowerExtension.complexWithHeads E).powDefined v 2 := .inr ⟨v0, 2, by norm_num⟩
    have h2 : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow v 2) 2⁻¹ := .inl (by rw [e2]; exact hv)
    have h3 : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow v 2) 2⁻¹) 1 :=
      .inr ⟨L.alg.ne_zero _ _ h2, 1, by simp⟩
    exact ⟨.inr ⟨v0, 0, by simp⟩, ⟨h1, h2⟩, h3⟩

end OSR.Rubi
