module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules014To055AndUnreleasedRule065AndVersion4_16Rules050To051
public import OSR.Toolkit.RootsOfMonomialPowers
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.SubstitutionDomain

/-!
# `(a + b (c x^q)^n)^p` for every exponent `n`

RUBI's rules #55 and 4.16 #51 substitute `y = ((c x^q)^n/c^n)^(1/(n q))` for an `n` that is not an integer:
`∫ (a + b (c x^q)^n)^p dx = (x/y) ∫ (a + b c^n y^(n q))^p dy`. The variants:

* `WithoutSignChange`: over ℝ with no point left out, for every `n ≠ 0`, unless `n` and `q` are integers and `n q` is odd (and not 1 or -1);
* `PositiveVariable`: over ℝ on `x > 0`, for every `n ≠ 0`;
* `AwayFromBranchCuts`: over ℂ, off the cut of `(c x^q)^n/c^n`, integers `n` included.

RUBI's rules #54 and unreleased #65 substitute `y = x^(1/k)` for a fraction `n` with the denominator `k`. `PositiveVariable` is the rule over ℝ on `x > 0`, for every `q`.

Each variant is refuted over the other field.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Over ℝ, no point left out: every `n ≠ 0`, unless `n` and `q` are integers and `n q` is odd (and not 1 or -1). -/
def rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange : CalculusRule := { rubi01_01_03_01Rule055BinomialPowerSubstitution with
  id := rubi01_01_03_01Rule055BinomialPowerSubstitution.id ++ "WithoutSignChange"
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .defined (.pow (.var "c") (.var "n")),
    .or (.or (.nint (.var "n")) (.nint (.var "q"))) (.or (.int (.app2 .mul (.app2 .mul (.var "n") (.var "q")) (.pow (.int 2) (.int (-1))))) (.int (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))))]
  description := "Rubi 4.17.3.0 1.1.3.1 #55: every n where the base of y has no sign change" }

/-- The heads `rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange` uses, with their registered meanings. -/
def rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange.heads : List HeadSemantics := []

/-- Over ℝ on `x > 0`: every `n ≠ 0` and `q ≠ 0` for which `c^n` has a value. -/
def rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_01_03_01Rule055BinomialPowerSubstitution with
  id := rubi01_01_03_01Rule055BinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .defined (.pow (.var "c") (.var "n")),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.int 0)))]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.1 #55: every n for x > 0" }

/-- The heads `rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- Over ℂ, off the cut of the base of `y`: `n q` is an integer, or `1/(n q)` is a real number from -1 to 1. -/
def rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts : CalculusRule := { rubi01_01_03_01Rule055BinomialPowerSubstitution with
  id := rubi01_01_03_01Rule055BinomialPowerSubstitution.id ++ "AwayFromBranchCuts"
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .defined (.pow (.var "c") (.var "n")),
    .or (.int (.app2 .mul (.var "n") (.var "q"))) (.ge (.int 1) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))),
    .or (.int (.app2 .mul (.var "n") (.var "q"))) (.ge (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1))) (.int (-1)))]
  offCutComplex := [(.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1))))]
  description := "Rubi 4.17.3.0 1.1.3.1 #55: every n off the cuts" }

/-- The heads `rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange_holds_real : rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.scaled_binomial_power_substitution (cs := rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange.conditions) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc => ?_
  simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange] at hc
  read_rule at hc
  have nq0 := mul_ne_zero hc.1 hc.2.1
  refine ⟨nq0, fun v _ h1 h2 => ?_⟩
  have hM := monomialPowerHasRootAt_real_of_conditions nq0 h1 h2 hc.2.2.1 (hc.2.2.2.imp_right (·.imp_right And.right))
  exact hM

theorem rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable.heads .real := by
  refine holdsForAllExponentsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable.heads]) (fun E env hc ht => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    obtain ⟨t, ht⟩ := ht
    have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Rule055BinomialPowerSubstitution] at hc ht ⊢
    read_rule at hc ht
    obtain ⟨s, -, h⟩ := exists_pos_of_binomial_of_monomial_power hc.2.2.1 hc.2.1 (hc.2.2.2.imp_right (·.imp_right And.right)) ht.1.2 ht.2
    refine ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, h2⟩, h3⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine L.scaled_binomial_power_substitution (cs := rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_01Rule055BinomialPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable] at hc
      read_rule at hc
      have nq0 := mul_ne_zero hc.1 hc.2.1
      refine ⟨nq0, fun v hw h1 h2 => ?_⟩
      have hv : 0 < v := by simpa using hw
      have hM := monomialPowerHasRootAt_real hc.2.2.1 nq0 (monomial_power_ratio_pos_of_pos hv hc.2.2.1)
      exact hM

theorem rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts_holds_complex : rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts.heads], fun E _ => ⟨?_, ?_⟩⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts] at hc
    read_rule at hc
    have hF := hF.mono fun v h => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    simp only [fun ρ e => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).1, fun ρ e => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).2]
    simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_01Rule055BinomialPowerSubstitution] at hF ⊢
    read_rule at hF ⊢
    have c0 : env "c" ≠ 0 := L.pow.ne_zero _ _ hc.2.2.1
    have K0 := L.alg.ne_zero _ _ hc.2.2.1
    refine ⟨(hF.filter_mono nhdsWithin_le_nhds).mono fun v h => ⟨h.1, hc.2.2.1, K0⟩, ?_⟩
    exact (HasNonzeroDerivativeNear.const_mul (((HasNonzeroDerivativeNear.var t).pow hc.2.1 (hF.mono fun v h => h.1.1)).const_mul c0 |>.pow hc.1 (hF.mono fun v h => h.1.2))
      (inv_ne_zero K0)).congr fun v => mul_comm _ _
  · have L := InterpretationLaws.complexWithHeads E
    refine L.scaled_binomial_power_substitution (cs := rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts.conditions)
      (F' := undefinedOnBranchCutsOf rubi01_01_03_01Rule055BinomialPowerSubstitution.body rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts.offCutComplex)
      (fun ρ => (ρ "c" * ρ "x" ^ ρ "q") ^ ρ "n" * (ρ "c" ^ ρ "n")⁻¹ ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      have h2 := (h1.2 (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (by simp [rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts])).2
      simp only [fun ρ e => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).1] at h2
      read_rule at h2
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts] at hc
      read_rule at hc
      have nq0 := mul_ne_zero hc.1 hc.2.1
      refine ⟨nq0, fun v hw h1 h2 => ?_⟩
      simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne] at hw
      exact monomialPowerHasRootAt_complex hc.2.2.1 nq0 hw (int_or_inverse_real_of_conditions hc.2.2.2.1 hc.2.2.2.2)

/-- `n = p = b = c = 1`, with `q` as given; the others are `0`. -/
def rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample {𝕜 : Type} [RCLike 𝕜] (q : 𝕜) : String → 𝕜 := fun s => if s = "q" then q else if s = "c" ∨ s = "n" ∨ s = "p" ∨ s = "b" then 1 else 0

/-- Where `y = (x^q)^(1/q)` has no value for an integer `q`, the rule is wrong. -/
theorem rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample_not_substitution {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hint : ∀ (u : 𝕜) (k : ℤ), u ≠ 0 → P.powDefined u k) {t : 𝕜} {j : ℤ} (t0 : t ≠ 0) (hy : ¬P.powDefined (t ^ j) ((j : 𝕜)⁻¹))
    {cs : List Condition} {G H : Expr} (hc : ∀ k ∈ cs, ConditionHoldsWithPowers I P (rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample (j : 𝕜)) k) :
    ¬SubstitutionHoldsForAllExponents I P "x" cs rubi01_01_03_01Rule055BinomialPowerSubstitution.body G [("I1", H)] [("I1", rootOfMonomialPower)] := by
  have sq : rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample (j : 𝕜) "q" = j := by simp [rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample]
  have sc : rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample (j : 𝕜) "c" = 1 := by simp [rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample]
  have sn : rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample (j : 𝕜) "n" = 1 := by simp [rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample]
  have sp : rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample (j : 𝕜) "p" = 1 := by simp [rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample]
  have sb : rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample (j : 𝕜) "b" = 1 := by simp [rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample]
  have sa : rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample (j : 𝕜) "a" = 0 := by simp [rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample]
  refine not_substitutionHoldsForAllExponents_of_variable_undefined (rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample (j : 𝕜)) t hc ?_ ?_
  · filter_upwards [isOpen_ne.mem_nhds t0] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_01Rule055BinomialPowerSubstitution]
    read_rule
    simp only [sq, sc, sn, sp, sb, sa]
    have h1 : P.powDefined v (j : 𝕜) := hint v j hv
    have h2 : P.powDefined (1 * P.pow v (j : 𝕜)) 1 := by simpa using hint _ 1 (mul_ne_zero one_ne_zero (L.alg.ne_zero _ _ h1))
    have h3 : P.powDefined (0 + 1 * P.pow (1 * P.pow v (j : 𝕜)) 1) 1 := by simpa using hint _ 1 (L.alg.ne_zero _ _ h2)
    exact ⟨⟨h1, h2⟩, h3⟩
  · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2]
    simp only [rootOfMonomialPower]
    read_rule
    simp only [sq, sc, sn]
    have e1 : ∀ u : 𝕜, P.pow u 1 = u := L.pow.pow_one
    rw [e1, e1, L.pow.pow_int, inv_one, mul_one, one_mul, one_mul]
    exact fun h => h.2.2.elim (fun h => absurd h.1 (by decide)) hy

/-- Over ℂ at `q = 2`, `x = i`: the integrand is `-1`, and `y = (x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange_not_holds_complex : ¬rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange.heads .complex := fun h => by
  refine rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample_not_substitution (InterpretationLaws.complexWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) (j := 2) Complex.I_ne_zero
    (not_powDefined_sqrt_zpow_I _) (fun k hk => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionWithoutSignChange, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
  · exact .inl (by simp)
  · exact .inl (complexWithHeads_two_mul_inv_int _)

/-- Over ℂ at `q = 2`, `x = i`: the integrand is `-1`, and `y = (x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  refine rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample_not_substitution (InterpretationLaws.complexWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) (j := 2) Complex.I_ne_zero
    (not_powDefined_sqrt_zpow_I _) (fun k hk => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  exact .inl (by simp)

/-- Over ℝ at `q = 3`, `x = -1`: the integrand is `-1`, and `y = (x^3)^(1/3)` has no value. -/
theorem rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts_not_holds_real : ¬rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts.heads .real := fun h => by
  refine rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample_not_substitution (InterpretationLaws.realWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) (j := 3) (t := -1) (by norm_num)
    (not_powDefined_cbrt_neg_one _) (fun k hk => ?_) (substitutionHolds_of_nil_real ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Rule055BinomialPowerSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_01Rule055BinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  exact .inl one_pos

/-- Over ℝ, no point left out: every `n ≠ 0`, unless `n` and `q` are integers and `n q` is odd (and not 1 or -1). -/
def rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange : CalculusRule := { rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution with
  id := rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution.id ++ "WithoutSignChange"
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .defined (.pow (.var "c") (.var "n")),
    .or (.or (.nint (.var "n")) (.nint (.var "q"))) (.or (.int (.app2 .mul (.app2 .mul (.var "n") (.var "q")) (.pow (.int 2) (.int (-1))))) (.int (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))))]
  description := "RUBI 4.16 1.1.3.1 #51: every n where the base of y has no sign change" }

/-- The heads `rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange` uses, with their registered meanings. -/
def rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange.heads : List HeadSemantics := []

/-- Over ℝ on `x > 0`: every `n ≠ 0` and `q ≠ 0` for which `c^n` has a value. -/
def rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution with
  id := rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .defined (.pow (.var "c") (.var "n")),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.int 0)))]
  offCutReal := [.var "x"]
  description := "RUBI 4.16 1.1.3.1 #51: every n for x > 0" }

/-- The heads `rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := []

/-- Over ℂ, off the cut of the base of `y`: `n q` is an integer, or `1/(n q)` is a real number from -1 to 1. -/
def rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts : CalculusRule := { rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution with
  id := rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution.id ++ "AwayFromBranchCuts"
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "q") (.int 0),
    .defined (.pow (.var "c") (.var "n")),
    .or (.int (.app2 .mul (.var "n") (.var "q"))) (.ge (.int 1) (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))),
    .or (.int (.app2 .mul (.var "n") (.var "q"))) (.ge (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1))) (.int (-1)))]
  offCutComplex := [(.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1))))]
  description := "RUBI 4.16 1.1.3.1 #51: every n off the cuts" }

/-- The heads `rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange_holds_real : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.scaled_binomial_power_substitution (cs := rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange.conditions) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc => ?_
  simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange] at hc
  read_rule at hc
  have nq0 := mul_ne_zero hc.1 hc.2.1
  refine ⟨nq0, fun v _ h1 h2 => ?_⟩
  have hM := monomialPowerHasRootAt_real_of_conditions nq0 h1 h2 hc.2.2.1 (hc.2.2.2.imp_right (·.imp_right And.right))
  exact hM

theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable.heads .real := by
  refine holdsForAllExponentsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable.heads]) (fun E env hc ht => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    obtain ⟨t, ht⟩ := ht
    have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
    simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution] at hc ht ⊢
    read_rule at hc ht
    obtain ⟨s, -, h⟩ := exists_pos_of_binomial_of_monomial_power hc.2.2.1 hc.2.1 (hc.2.2.2.imp_right (·.imp_right And.right)) ht.1.2 ht.2
    refine ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, h2⟩, h3⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using h1
  · have L := InterpretationLaws.realWithHeads E
    refine L.scaled_binomial_power_substitution (cs := rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution.body [.var "x"])
      (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable] at hc
      read_rule at hc
      have nq0 := mul_ne_zero hc.1 hc.2.1
      refine ⟨nq0, fun v hw h1 h2 => ?_⟩
      have hv : 0 < v := by simpa using hw
      have hM := monomialPowerHasRootAt_real hc.2.2.1 nq0 (monomial_power_ratio_pos_of_pos hv hc.2.2.1)
      exact hM

theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts_holds_complex : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts.heads], fun E _ => ⟨?_, ?_⟩⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts] at hc
    read_rule at hc
    have hF := hF.mono fun v h => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    simp only [fun ρ e => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).1, fun ρ e => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).2]
    simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts, rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution] at hF ⊢
    read_rule at hF ⊢
    have c0 : env "c" ≠ 0 := L.pow.ne_zero _ _ hc.2.2.1
    have K0 := L.alg.ne_zero _ _ hc.2.2.1
    refine ⟨(hF.filter_mono nhdsWithin_le_nhds).mono fun v h => ⟨h.1, hc.2.2.1, K0⟩, ?_⟩
    exact (HasNonzeroDerivativeNear.const_mul (((HasNonzeroDerivativeNear.var t).pow hc.2.1 (hF.mono fun v h => h.1.1)).const_mul c0 |>.pow hc.1 (hF.mono fun v h => h.1.2))
      (inv_ne_zero K0)).congr fun v => mul_comm _ _
  · have L := InterpretationLaws.complexWithHeads E
    refine L.scaled_binomial_power_substitution (cs := rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts.conditions)
      (F' := undefinedOnBranchCutsOf rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution.body rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts.offCutComplex)
      (fun ρ => (ρ "c" * ρ "x" ^ ρ "q") ^ ρ "n" * (ρ "c" ^ ρ "n")⁻¹ ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      have h2 := (h1.2 (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1)))) (by simp [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts])).2
      simp only [fun ρ e => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ e).1] at h2
      read_rule at h2
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts] at hc
      read_rule at hc
      have nq0 := mul_ne_zero hc.1 hc.2.1
      refine ⟨nq0, fun v hw h1 h2 => ?_⟩
      simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne] at hw
      exact monomialPowerHasRootAt_complex hc.2.2.1 nq0 hw (int_or_inverse_real_of_conditions hc.2.2.2.1 hc.2.2.2.2)

/-- `n = p = b = c = 1`, with `q` as given; the others are `0`. -/
def rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample {𝕜 : Type} [RCLike 𝕜] (q : 𝕜) : String → 𝕜 := fun s => if s = "q" then q else if s = "c" ∨ s = "n" ∨ s = "p" ∨ s = "b" then 1 else 0

/-- Where `y = (x^q)^(1/q)` has no value for an integer `q`, the rule is wrong. -/
theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample_not_substitution {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hint : ∀ (u : 𝕜) (k : ℤ), u ≠ 0 → P.powDefined u k) {t : 𝕜} {j : ℤ} (t0 : t ≠ 0) (hy : ¬P.powDefined (t ^ j) ((j : 𝕜)⁻¹))
    {cs : List Condition} {G H : Expr} (hc : ∀ k ∈ cs, ConditionHoldsWithPowers I P (rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample (j : 𝕜)) k) :
    ¬SubstitutionHoldsForAllExponents I P "x" cs rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution.body G [("I1", H)] [("I1", rootOfMonomialPower)] := by
  have sq : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample (j : 𝕜) "q" = j := by simp [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample]
  have sc : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample (j : 𝕜) "c" = 1 := by simp [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample]
  have sn : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample (j : 𝕜) "n" = 1 := by simp [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample]
  have sp : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample (j : 𝕜) "p" = 1 := by simp [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample]
  have sb : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample (j : 𝕜) "b" = 1 := by simp [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample]
  have sa : rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample (j : 𝕜) "a" = 0 := by simp [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample]
  refine not_substitutionHoldsForAllExponents_of_variable_undefined (rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample (j : 𝕜)) t hc ?_ ?_
  · filter_upwards [isOpen_ne.mem_nhds t0] with v hv
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
    simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitution]
    read_rule
    simp only [sq, sc, sn, sp, sb, sa]
    have h1 : P.powDefined v (j : 𝕜) := hint v j hv
    have h2 : P.powDefined (1 * P.pow v (j : 𝕜)) 1 := by simpa using hint _ 1 (mul_ne_zero one_ne_zero (L.alg.ne_zero _ _ h1))
    have h3 : P.powDefined (0 + 1 * P.pow (1 * P.pow v (j : 𝕜)) 1) 1 := by simpa using hint _ 1 (L.alg.ne_zero _ _ h2)
    exact ⟨⟨h1, h2⟩, h3⟩
  · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2]
    simp only [rootOfMonomialPower]
    read_rule
    simp only [sq, sc, sn]
    have e1 : ∀ u : 𝕜, P.pow u 1 = u := L.pow.pow_one
    rw [e1, e1, L.pow.pow_int, inv_one, mul_one, one_mul, one_mul]
    exact fun h => h.2.2.elim (fun h => absurd h.1 (by decide)) hy

/-- Over ℂ at `q = 2`, `x = i`: the integrand is `-1`, and `y = (x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange_not_holds_complex : ¬rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange.heads .complex := fun h => by
  refine rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample_not_substitution (InterpretationLaws.complexWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) (j := 2) Complex.I_ne_zero
    (not_powDefined_sqrt_zpow_I _) (fun k hk => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionWithoutSignChange, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
  · exact .inl (by simp)
  · exact .inl (complexWithHeads_two_mul_inv_int _)

/-- Over ℂ at `q = 2`, `x = i`: the integrand is `-1`, and `y = (x^2)^(1/2)` has no value. -/
theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  refine rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample_not_substitution (InterpretationLaws.complexWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) (j := 2) Complex.I_ne_zero
    (not_powDefined_sqrt_zpow_I _) (fun k hk => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  exact .inl (by simp)

/-- Over ℝ at `q = 3`, `x = -1`: the integrand is `-1`, and `y = (x^3)^(1/3)` has no value. -/
theorem rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts_not_holds_real : ¬rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts.heads .real := fun h => by
  refine rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample_not_substitution (InterpretationLaws.realWithHeads _) (fun u k hu => .inr ⟨hu, k, rfl⟩) (j := 3) (t := -1) (by norm_num)
    (not_powDefined_cbrt_neg_one _) (fun k hk => ?_) (substitutionHolds_of_nil_real ⟨rfl, rfl, rfl⟩ h)
  simp only [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_01Version4_16Rule051BinomialPowerSubstitutionPowerSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
  exact .inl one_pos

/-- Over ℝ on `x > 0`: every `q`. For an even `q` the integrand also has a value for `x < 0`, where `x^(1/k)` has none. -/
def rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_01_03_01Rule054BinomialPowerSubstitution with
  id := rubi01_01_03_01Rule054BinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .gt (.var "c") (.int 0)]
  offCutReal := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.1 #54: every q for x > 0" }

/-- The heads `rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc ⟨t, ht⟩
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have ht := ht.mono fun v h => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    simp only [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Rule054BinomialPowerSubstitution] at hc ht ⊢
    read_rule at hc ht
    have h1 := ht.self_of_nhds.1
    obtain ⟨ε, e1, h2, e2⟩ := exists_sign_of_pow_pos h1.1 ((mul_pos_iff_of_pos_left hc.2.2).1 (h1.2.resolve_right fun h => hc.2.1 h.2))
    have hT : Filter.Tendsto (fun v : ℝ => ε * v) (𝓝 (ε * t)) (𝓝 t) := by
      have h3 : Filter.Tendsto (fun v : ℝ => ε * v) (𝓝 (ε * t)) (𝓝 (ε * (ε * t))) := (show Continuous fun v : ℝ => ε * v by fun_prop).tendsto _
      rwa [← mul_assoc, e1, one_mul] at h3
    refine ⟨ε * t, ?_⟩
    filter_upwards [hT.eventually ht, lt_mem_nhds h2] with v hv v0
    have hv : ((PowerExtension.realWithHeads E).powDefined (ε * v) (env "q") ∧ (PowerExtension.realWithHeads E).powDefined (env "c" * (ε * v) ^ env "q") (env "n")) ∧
      (PowerExtension.realWithHeads E).powDefined (env "a" + env "b" * (env "c" * (ε * v) ^ env "q") ^ env "n") (env "p") := hv
    rw [e2] at hv
    refine (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, fun e he => ?_⟩
    · read_rule
      exact ⟨⟨.inl v0, hv.1.2⟩, hv.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using v0
  · have L := InterpretationLaws.realWithHeads E
    refine L.root_through_denominator_substitution (hE Heads.denominator (by simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable.heads]) _ rfl) (cs := rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable.conditions)
      (F' := undefinedOnBranchCutsOf rubi01_01_03_01Rule054BinomialPowerSubstitution.body [.var "x"]) (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable] at hc
      read_rule at hc
      refine ⟨hc.1, fun v hw _ _ => ?_⟩
      have hv : 0 < v := by simpa using hw
      exact ⟨.realWithHeads E (.real hc.2.2 hv _), fun k _ => .realWithHeads E (.real hv _)⟩

/-- `q = 2`, `n = 1/2`, `c = b = p = 1`; the others are `0`. -/
def rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample : String → ℂ := fun s => if s = "q" then 2 else if s = "n" then ((1 / 2 : ℚ) : ℂ) else if s = "c" ∨ s = "b" ∨ s = "p" then 1 else 0

/-- Over ℂ at `q = 2`, `n = 1/2`, `x = -1`: the integrand is `1`, and `x^(1/2)` has no value. -/
theorem rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) := hE Heads.denominator (by simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable.heads]) _ rfl
  refine not_substitutionHoldsForAllExponents_of_variable_undefined rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample (-1) (fun k hk => ?_) ?_
    (not_definedWithPowers_rootThroughDenominator hD (by simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Rule054BinomialPowerSubstitution, rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample]) (by simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Rule054BinomialPowerSubstitution])) (substitutionHolds_of_admits_complex hE ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨trivial, 1 / 2, by simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample, evalWithPowers]⟩
    · simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
      exact fun k => two_inv_ne_int k
    · simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
  · have h1 : ContinuousAt (fun v : ℂ => v ^ 2) (-1) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0), h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.one_mem_slitPlane]))] with v v0 hv
    have L := InterpretationLaws.complexWithHeads E
    simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Rule054BinomialPowerSubstitution, rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample, DefinedWithPowers, evalWithPowers]
    have e2 : (PowerExtension.complexWithHeads E).pow v 2 = v ^ 2 := Complex.cpow_ofNat v 2
    have h1 : (PowerExtension.complexWithHeads E).powDefined v 2 := .inr ⟨v0, 2, by norm_num⟩
    have h2 : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow v 2) 2⁻¹ := .inl (by rw [e2]; exact hv)
    have h3 : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow v 2) 2⁻¹) 1 :=
      .inr ⟨L.alg.ne_zero _ _ h2, 1, by simp⟩
    exact ⟨⟨h1, h2⟩, h3⟩

theorem rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable_not_holds_with_principal_values : ¬rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) := hE Heads.denominator (by simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable.heads]) _ rfl
  refine new_variable_defined_at (x := "x") h ⟨rfl, rfl, rfl⟩ rfl rfl hE rfl rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample (by constants_off_cuts [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample, rubi01_01_03_01Rule054BinomialPowerSubstitution]) (-1) (fun k hk => ?_) ?_
    (not_definedWithPowers_rootThroughDenominator hD (by simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Rule054BinomialPowerSubstitution, rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample]) (by simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Rule054BinomialPowerSubstitution]))
  · simp only [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨trivial, 1 / 2, by simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample, evalWithPowers]⟩
    · simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
      exact fun k => two_inv_ne_int k
    · simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
  · have h1 : ContinuousAt (fun v : ℂ => v ^ 2) (-1) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0), h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.one_mem_slitPlane]))] with v v0 hv
    have L := InterpretationLaws.complexWithHeads E
    simp [rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01Rule054BinomialPowerSubstitution, rubi01_01_03_01Rule054BinomialPowerSubstitutionPositiveVariableSample, DefinedWithPowers, evalWithPowers]
    have e2 : (PowerExtension.complexWithHeads E).pow v 2 = v ^ 2 := Complex.cpow_ofNat v 2
    have h1 : (PowerExtension.complexWithHeads E).powDefined v 2 := .inr ⟨v0, 2, by norm_num⟩
    have h2 : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow v 2) 2⁻¹ := .inl (by rw [e2]; exact hv)
    have h3 : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow v 2) 2⁻¹) 1 :=
      .inr ⟨L.alg.ne_zero _ _ h2, 1, by simp⟩
    exact ⟨⟨h1, h2⟩, h3⟩

/-- Over ℝ on `x > 0`: every `q`. For an even `q` the integrand also has a value for `x < 0`, where `x^(1/k)` has none. -/
def rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable : CalculusRule := { rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution with
  id := rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution.id ++ "PositiveVariable"
  conditions := [.rat (.var "n"),
    .nint (.var "n"),
    .gt (.var "c") (.int 0)]
  offCutReal := [.var "x"]
  description := "RUBI unreleased 1.1.3.1 #65: every q for x > 0" }

/-- The heads `rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable_holds_real : rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable.heads, Heads.denominator], fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc ⟨t, ht⟩
    have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    have ht := ht.mono fun v h => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    simp only [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution] at hc ht ⊢
    read_rule at hc ht
    have h1 := ht.self_of_nhds.1
    obtain ⟨ε, e1, h2, e2⟩ := exists_sign_of_pow_pos h1.1 ((mul_pos_iff_of_pos_left hc.2.2).1 (h1.2.resolve_right fun h => hc.2.1 h.2))
    have hT : Filter.Tendsto (fun v : ℝ => ε * v) (𝓝 (ε * t)) (𝓝 t) := by
      have h3 : Filter.Tendsto (fun v : ℝ => ε * v) (𝓝 (ε * t)) (𝓝 (ε * (ε * t))) := (show Continuous fun v : ℝ => ε * v by fun_prop).tendsto _
      rwa [← mul_assoc, e1, one_mul] at h3
    refine ⟨ε * t, ?_⟩
    filter_upwards [hT.eventually ht, lt_mem_nhds h2] with v hv v0
    have hv : ((PowerExtension.realWithHeads E).powDefined (ε * v) (env "q") ∧ (PowerExtension.realWithHeads E).powDefined (env "c" * (ε * v) ^ env "q") (env "n")) ∧
      (PowerExtension.realWithHeads E).powDefined (env "a" + env "b" * (env "c" * (ε * v) ^ env "q") ^ env "n") (env "p") := hv
    rw [e2] at hv
    refine (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, fun e he => ?_⟩
    · read_rule
      exact ⟨⟨.inl v0, hv.1.2⟩, hv.2⟩
    · obtain rfl := List.mem_singleton.1 he
      simpa [DefinedWithPowers, evalWithPowers] using v0
  · have L := InterpretationLaws.realWithHeads E
    refine L.root_through_denominator_substitution (hE Heads.denominator (by simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable.heads]) _ rfl) (cs := rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable.conditions)
      (F' := undefinedOnBranchCutsOf rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution.body [.var "x"]) (fun ρ => 0 < ρ "x") (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable] at hc
      read_rule at hc
      refine ⟨hc.1, fun v hw _ _ => ?_⟩
      have hv : 0 < v := by simpa using hw
      exact ⟨.realWithHeads E (.real hc.2.2 hv _), fun k _ => .realWithHeads E (.real hv _)⟩

/-- `q = 2`, `n = 1/2`, `c = b = p = 1`; the others are `0`. -/
def rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample : String → ℂ := fun s => if s = "q" then 2 else if s = "n" then ((1 / 2 : ℚ) : ℂ) else if s = "c" ∨ s = "b" ∨ s = "p" then 1 else 0

/-- Over ℂ at `q = 2`, `n = 1/2`, `x = -1`: the integrand is `1`, and `x^(1/2)` has no value. -/
theorem rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable_not_holds_complex : ¬rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) := hE Heads.denominator (by simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable.heads]) _ rfl
  refine not_substitutionHoldsForAllExponents_of_variable_undefined rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample (-1) (fun k hk => ?_) ?_
    (not_definedWithPowers_rootThroughDenominator hD (by simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample]) (by simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution])) (substitutionHolds_of_admits_complex hE ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨trivial, 1 / 2, by simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample, evalWithPowers]⟩
    · simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
      exact fun k => two_inv_ne_int k
    · simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
  · have h1 : ContinuousAt (fun v : ℂ => v ^ 2) (-1) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0), h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.one_mem_slitPlane]))] with v v0 hv
    have L := InterpretationLaws.complexWithHeads E
    simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample, DefinedWithPowers, evalWithPowers]
    have e2 : (PowerExtension.complexWithHeads E).pow v 2 = v ^ 2 := Complex.cpow_ofNat v 2
    have h1 : (PowerExtension.complexWithHeads E).powDefined v 2 := .inr ⟨v0, 2, by norm_num⟩
    have h2 : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow v 2) 2⁻¹ := .inl (by rw [e2]; exact hv)
    have h3 : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow v 2) 2⁻¹) 1 :=
      .inr ⟨L.alg.ne_zero _ _ h2, 1, by simp⟩
    exact ⟨⟨h1, h2⟩, h3⟩

theorem rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable_not_holds_with_principal_values : ¬rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable.heads .complex := fun h => by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) := hE Heads.denominator (by simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable.heads]) _ rfl
  refine new_variable_defined_at (x := "x") h ⟨rfl, rfl, rfl⟩ rfl rfl hE rfl rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample (by constants_off_cuts [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution]) (-1) (fun k hk => ?_) ?_
    (not_definedWithPowers_rootThroughDenominator hD (by simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample]) (by simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution]))
  · simp only [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨trivial, 1 / 2, by simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample, evalWithPowers]⟩
    · simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq]
      exact fun k => two_inv_ne_int k
    · simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact complexWithHeads_zero_lt_one _
  · have h1 : ContinuousAt (fun v : ℂ => v ^ 2) (-1) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0), h1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.one_mem_slitPlane]))] with v v0 hv
    have L := InterpretationLaws.complexWithHeads E
    simp [rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariable, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitution, rubi01_01_03_01UnreleasedRule065BinomialPowerSubstitutionPositiveVariableSample, DefinedWithPowers, evalWithPowers]
    have e2 : (PowerExtension.complexWithHeads E).pow v 2 = v ^ 2 := Complex.cpow_ofNat v 2
    have h1 : (PowerExtension.complexWithHeads E).powDefined v 2 := .inr ⟨v0, 2, by norm_num⟩
    have h2 : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow v 2) 2⁻¹ := .inl (by rw [e2]; exact hv)
    have h3 : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow ((PowerExtension.complexWithHeads E).pow v 2) 2⁻¹) 1 :=
      .inr ⟨L.alg.ne_zero _ _ h2, 1, by simp⟩
    exact ⟨⟨h1, h2⟩, h3⟩

end OSR.Rubi
