module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_03.StatedRules001To072AndVersion4_16Rule015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.SubstitutionDomain

/-!
# `(a + b x^n)^p/(c + d x^n)` with `y = x/(a + b x^n)^(1/n)` for every exponent

The rule 1.1.3.3 #6 of Rubi 4.17.3.0 substitutes this `y` for an integer `n` with `n p + 1 = 0`. Its variants:

* `PositiveBase`: over ℝ, where `a + b x^n > 0`, for every `n`. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, for `a > 0`, `b ≥ 0` and every real `n` from -1 to 1.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Over ℝ, where `a + b x^n > 0`: every `n ≠ 0` with `n p + 1 = 0`. For an integer `p`, `a` or `b` must be positive. -/
def rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase : CalculusRule := { rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution with
  id := rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution.id ++ "PositiveBase"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0),
    .or (.nint (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)))]
  offCutReal := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  description := "Rubi 4.17.3.0 1.1.3.3 #6: every n where the base is positive" }

/-- The heads `rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase` uses, with their registered meanings. -/
def rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase.heads : List HeadSemantics := []

/-- For `a > 0`, `b ≥ 0` and every real `n` from -1 to 1 with `n p + 1 = 0`: over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents : CalculusRule := { rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution with
  id := rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution.id ++ "SmallExponents"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.int 1)) (.int 0),
    .gt (.var "a") (.int 0),
    .ge (.var "b") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.3 #6: every n from -1 to 1 for a > 0 and b >= 0" }

/-- The heads `rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase_holds_real : rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase, rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution] at hc ht ⊢
    read_rule at hc
    have n0 : env "n" ≠ 0 := fun h => by rw [h, zero_mul, zero_add] at hc; exact one_ne_zero hc.1
    by_cases hp : ∃ k : ℤ, env "p" = k
    swap
    · refine ⟨t, ht.mono fun v h => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨h, fun e he => ?_⟩⟩
      have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
      read_rule at h
      obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule; exact h.1.1
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact Or.resolve_right h.1.2 fun h => hp h.2
    have hcd : env "c" ≠ 0 ∨ env "d" ≠ 0 := by
      have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
      read_rule at h
      by_contra h0
      push Not at h0
      exact h.2.2 (by rw [h0.1, h0.2, zero_mul, add_zero])
    obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos_and_ne n0 (hc.2.2.resolve_left (not_not.2 hp)) hcd
    refine ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h2⟩, .inl h1, h3⟩
    · obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule; exact .inl h1
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine L.quotient_by_root_over_binomial_substitution (cs := rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution.body [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))])
      (fun ρ => 0 < ρ "a" + ρ "b" * ρ "x" ^ ρ "n") (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 _ (List.mem_singleton_self _)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2
      read_rule at h2
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase] at hc
      read_rule at hc
      have n0 : env "n" ≠ 0 := fun h => by rw [h, zero_mul, zero_add] at hc; exact one_ne_zero hc.1
      refine ⟨hc.2.1, n0, hc.1, fun v hw h1 h2 => ?_⟩
      have hw : 0 < env "a" + env "b" * v ^ env "n" := by simpa using hw
      have hR := isQuotientByRootAt_real (E := E) (m := 0) (p := env "p") (s := 0) n0 h1 (.inr ⟨L.pow.ne_zero _ _ h1, 0, by simp⟩) hw (.inr ⟨hc.2.1, 0, by simp⟩)
      exact ⟨hR.root, hR.pow_n⟩

theorem rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents_holds_real : rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.quotient_by_root_over_binomial_substitution (cs := rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents.conditions) (fun _ => True) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc => ?_
  simp only [rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents] at hc
  read_rule at hc
  have n0 : env "n" ≠ 0 := fun h => by rw [h, zero_mul, zero_add] at hc; exact one_ne_zero hc.1
  refine ⟨ne_of_gt hc.2.1, n0, hc.1, fun v _ h1 h2 => ?_⟩
  have hR := isQuotientByRootAt_real_of_small_exponent (E := E) (m := 0) n0 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 h1 (.inr ⟨L.pow.ne_zero _ _ h1, 0, by simp⟩) h2 rfl
  exact ⟨hR.root, hR.pow_n⟩

theorem rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents_holds_complex : rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine L.quotient_by_root_over_binomial_substitution (cs := rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionSmallExponents] at hc
      read_rule at hc
      have n0 : env "n" ≠ 0 := fun h => by rw [h, zero_mul, zero_add] at hc; exact one_ne_zero hc.1
      refine ⟨fun h => ?_, n0, hc.1, fun v hw h1 h2 => ?_⟩
      · have h1 := hc.2.1; rw [h] at h1; exact absurd h1.2.2 (lt_irrefl _)
      have hv : v ∈ Complex.slitPlane := by simpa using hw
      have hR := isQuotientByRootAt_complex_of_conditions (E := E) (m := 0) (p := env "p") (s := 0) n0 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hv
      exact ⟨hR.root, hR.pow_n⟩

/-- The values for the counterexample over ℂ: `a = c = 1`, `b = -1`, `d = 0`, `n = 1/2`, `p = -2`. -/
def rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionNegativeQuotientSample : String → ℂ := fun v =>
  if v = "b" then -1 else if v = "d" then 0 else if v = "n" then (2 : ℂ)⁻¹ else if v = "p" then -2 else 1

/-- Over ℂ at `a = c = 1`, `b = -1`, `d = 0`, `n = 1/2`, `p = -2`, `x = i/2`: the integrand has a value, but `y = -1`, and `y^(1/2)` has none. -/
theorem rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase_not_holds_complex : ¬rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  refine not_substitution_over_binomial_of_negative_quotient rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionNegativeQuotientSample ⟨rfl, rfl, rfl⟩ (fun k hk => ?_) (fun v h1 h2 => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl <;> simp [rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionNegativeQuotientSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    exact .inl (complexWithHeads_zero_lt_one _)
  · simp only [rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionPositiveBase, rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitution]
    read_rule
    simp [rubi01_01_03_03Rule006BinomialPowerOverBinomialSubstitutionNegativeQuotientSample]
    refine ⟨⟨.inl h1, .inr ⟨?_, -2, by simp⟩⟩, .inl h1⟩
    rw [neg_one_mul] at h2
    exact h2

end OSR.Rubi
