module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules003To057AndUnreleasedRule066AndVersion4_16Rules007To011
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.QuotientByRootForEveryExponent
import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.SubstitutionDomain

/-!
# `(a + b x^n)^p` with `y = x/(a + b x^n)^(1/n)` for every exponent

RUBI's rules #33 and #34 substitute this `y` for integers `n` and a fraction `p`: `∫ (a + b x^n)^p dx = a^s ∫ (1 - b y^n)^(-s - 1) dy` with
`s = p + 1/n`. #34 writes `a^s` as `(a/(a + b x^n))^s (a + b x^n)^s`. The variants of both rules:

* `PositiveBase`: over ℝ, where `a + b x^n > 0`, for every `n ≠ 0` and every `p`. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, for `a > 0`, `b ≥ 0` and every real `n ≠ 0` from -1 to 1.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Over ℝ, where `a + b x^n > 0`: every `n ≠ 0` and `p`, if `a > 0` or `p + 1/n` is an integer. For an integer `p`, `a` or `b` must be positive. -/
def rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase : CalculusRule := { rubi01_01_03_01Rule033BinomialPowerSubstitution with
  id := rubi01_01_03_01Rule033BinomialPowerSubstitution.id ++ "PositiveBase"
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .or (.gt (.var "a") (.int 0)) (.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))),
    .or (.nint (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)))]
  offCutReal := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  description := "Rubi 4.17.3.0 1.1.3.1 #33: every exponent where the base is positive" }

/-- The heads `rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase` uses, with their registered meanings. -/
def rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase.heads : List HeadSemantics := []

/-- For `a > 0`, `b ≥ 0` and every real `n ≠ 0` from -1 to 1: over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi01_01_03_01Rule033BinomialPowerSubstitution with
  id := rubi01_01_03_01Rule033BinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .gt (.var "a") (.int 0),
    .ge (.var "b") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.1 #33: every n from -1 to 1 for a > 0 and b >= 0" }

/-- The heads `rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase_holds_real : rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase, rubi01_01_03_01Rule033BinomialPowerSubstitution] at hc ht ⊢
    read_rule at hc
    by_cases hp : ∃ k : ℤ, env "p" = k
    swap
    · refine ⟨t, ht.mono fun v h => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨h, fun e he => ?_⟩⟩
      have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
      read_rule at h
      obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule; exact h.1
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact Or.resolve_right h.2 fun h => hp h.2
    obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos hc.1 (hc.2.2.2.resolve_left (not_not.2 hp))
    refine ⟨s, h.mono fun v ⟨h1, h2⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h2⟩
    · obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule; exact .inl h1
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine L.quotient_by_root_substitution (cs := rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_01Rule033BinomialPowerSubstitution.body [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))])
      (fun ρ => 0 < ρ "a" + ρ "b" * ρ "x" ^ ρ "n") (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 _ (List.mem_singleton_self _)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2
      read_rule at h2
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase] at hc
      read_rule at hc
      refine ⟨hc.1, fun v hw h1 h2 => ?_⟩
      have hw : 0 < env "a" + env "b" * v ^ env "n" := by simpa using hw
      have hR := isQuotientByRootAt_real (E := E) (m := 0) (p := env "p") hc.1 h1 (show 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, (0 : ℝ) = k from .inr ⟨L.pow.ne_zero _ _ h1, 0, by simp⟩) hw (hc.2.2.1.imp_right fun h => ⟨hc.2.1, by simpa only [one_mul] using h.2⟩)
      refine ⟨hR, ?_⟩
      read_rule
      simp only [one_mul, hc.1, hR.coeff, not_false_eq_true, and_self, or_true]

theorem rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents_holds_real : rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.quotient_by_root_substitution (cs := rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents.conditions) (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc => ?_
  simp only [rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents] at hc
  read_rule at hc
  refine ⟨hc.1, fun v _ h1 h2 => ?_⟩
  have hR := isQuotientByRootAt_real_of_small_exponent (E := E) (m := 0) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 h1 (show 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, (0 : ℝ) = k from .inr ⟨L.pow.ne_zero _ _ h1, 0, by simp⟩) h2 (s := env "p" + (env "n")⁻¹) (by rw [zero_add, one_mul])
  refine ⟨hR, ?_⟩
  read_rule
  simp only [one_mul, hc.1, hR.coeff, not_false_eq_true, and_self, or_true]

theorem rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine L.quotient_by_root_substitution (cs := rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_01Rule033BinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01Rule033BinomialPowerSubstitutionSmallExponents] at hc
      read_rule at hc
      refine ⟨hc.1, fun v hw h1 h2 => ?_⟩
      have hv : v ∈ Complex.slitPlane := by simpa using hw
      have hR := isQuotientByRootAt_complex_of_conditions (E := E) (m := 0) (p := env "p") (s := env "p" + (env "n")⁻¹) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hv
      refine ⟨hR, ?_⟩
      read_rule
      simp only [one_mul, hc.1, hR.coeff, not_false_eq_true, and_self, or_true]

/-- `a = b = p = 1`, `n = 2`: at `x = 2 i` the base `1 + x^2` is `-3`. -/
def rubi01_01_03_01Rule033BinomialPowerSubstitutionNegativeBaseSample : String → ℂ := fun v => if v = "n" then 2 else 1

/-- Over ℂ at `n = 2`, `a = b = p = 1`, `x = 2 i`: the integrand is `-3`, and `y = x/(1 + x^2)^(1/2)` has no value, because `1 + x^2 = -3` lies on the cut. -/
theorem rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase_not_holds_off_all_cuts : ¬rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase.HoldsOffAllCutsWithHeads rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase.heads .complex := fun h => by
  refine not_substitution_of_negative_base rubi01_01_03_01Rule033BinomialPowerSubstitutionNegativeBaseSample ⟨rfl, rfl, rfl, rfl⟩ (fun k hk => ?_) (fun v _ h1 h2 => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_01Rule033BinomialPowerSubstitutionNegativeBaseSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · exact .inl (complexWithHeads_zero_lt_one _)
    · exact complexWithHeads_zero_lt_one _
  · simp only [rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase, rubi01_01_03_01Rule033BinomialPowerSubstitution]
    read_rule
    simpa [rubi01_01_03_01Rule033BinomialPowerSubstitutionNegativeBaseSample] using And.intro h1 h2

/-- The substituted variable still requires a fractional power of the varying base `1 + x² = -3` at `x = 2i`. -/
theorem rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase_not_holds_complex : ¬rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env := rubi01_01_03_01Rule033BinomialPowerSubstitutionNegativeBaseSample
  have L := InterpretationLaws.complexWithHeads E
  have e : (1 : ℂ) + (2 * Complex.I) ^ 2 = -3 := by rw [mul_pow, Complex.I_sq]; norm_num
  have hc : ∀ c ∈ rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c := by
    intro k hk
    simp only [rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [env, rubi01_01_03_01Rule033BinomialPowerSubstitutionNegativeBaseSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · exact .inl (complexWithHeads_zero_lt_one _)
    · exact complexWithHeads_zero_lt_one _
  have hK : rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase.ConstantsAreOffCuts E env := by
    constants_off_cuts [rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase, rubi01_01_03_01Rule033BinomialPowerSubstitution, env, rubi01_01_03_01Rule033BinomialPowerSubstitutionNegativeBaseSample]
  have hF : ∀ v : ℂ, (PowerExtension.complexWithHeads E).powDefined v 1 →
      (PowerExtension.complexWithHeads E).powDefined v 2 →
      (PowerExtension.complexWithHeads E).powDefined (1 + (PowerExtension.complexWithHeads E).pow v 2) 1 →
      TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase.body := by
    intro v _ h1 h2
    simp only [rubi01_01_03_01Rule033BinomialPowerSubstitutionPositiveBase, rubi01_01_03_01Rule033BinomialPowerSubstitution]
    read_rule
    simpa [env, rubi01_01_03_01Rule033BinomialPowerSubstitutionNegativeBaseSample] using And.intro h1 h2
  refine new_variable_defined_at (x := "x") (g := quotientByRoot) h ⟨rfl, rfl, rfl⟩ rfl rfl hE rfl env hK (2 * Complex.I) hc ?_ ?_
  · have k : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (2 * Complex.I) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show 2 * Complex.I ≠ 0 by simp), k.eventually_ne (show (1 : ℂ) + (2 * Complex.I) ^ 2 ≠ 0 by rw [e]; norm_num)] with v h1 h2
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hF v (.inr ⟨h1, 1, by simp⟩) (.inr ⟨h1, 2, by simp⟩) (.inr ⟨?_, 1, by simp⟩))
    change (1 : ℂ) + v ^ (2 : ℂ) ≠ 0
    exact_mod_cast h2
  · intro hg
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hg
    simp only [quotientByRoot, binomialInX] at h
    read_rule at h
    simp only [env, rubi01_01_03_01Rule033BinomialPowerSubstitutionNegativeBaseSample, one_mul, String.reduceEq, ite_true, ite_false] at h
    have e2 : (1 : ℂ) + (PowerExtension.complexWithHeads E).pow (2 * Complex.I) 2 = -3 := by
      change (1 : ℂ) + (2 * Complex.I) ^ (2 : ℂ) = -3
      rw [← e]; norm_cast
    rw [e2] at h
    have h3 : ¬(PowerExtension.complexWithHeads E).powDefined (-3) (2 : ℂ)⁻¹ := fun h => by
      rcases h with h | ⟨-, k, hk⟩
      · rcases h with h | h <;> norm_num at h
      · exact two_inv_ne_int k hk
    exact h.1.2.2.elim (fun h => absurd h.1 (by decide)) h3


/-- Over ℝ, where `a + b x^n > 0`: every `n ≠ 0` and `p`, if `a > 0` or `p + 1/n` is an integer. For an integer `p`, `a` or `b` must be positive. -/
def rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase : CalculusRule := { rubi01_01_03_01Rule034BinomialPowerSubstitution with
  id := rubi01_01_03_01Rule034BinomialPowerSubstitution.id ++ "PositiveBase"
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .or (.gt (.var "a") (.int 0)) (.int (.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))),
    .or (.nint (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)))]
  offCutReal := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  description := "Rubi 4.17.3.0 1.1.3.1 #34: every exponent where the base is positive" }

/-- The heads `rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase` uses, with their registered meanings. -/
def rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase.heads : List HeadSemantics := []

/-- For `a > 0`, `b ≥ 0` and every real `n ≠ 0` from -1 to 1: over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi01_01_03_01Rule034BinomialPowerSubstitution with
  id := rubi01_01_03_01Rule034BinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .gt (.var "a") (.int 0),
    .ge (.var "b") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.1 #34: every n from -1 to 1 for a > 0 and b >= 0" }

/-- The heads `rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase_holds_real : rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase, rubi01_01_03_01Rule034BinomialPowerSubstitution] at hc ht ⊢
    read_rule at hc
    by_cases hp : ∃ k : ℤ, env "p" = k
    swap
    · refine ⟨t, ht.mono fun v h => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨h, fun e he => ?_⟩⟩
      have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
      read_rule at h
      obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule; exact h.1
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact Or.resolve_right h.2 fun h => hp h.2
    obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos hc.1 (hc.2.2.2.resolve_left (not_not.2 hp))
    refine ⟨s, h.mono fun v ⟨h1, h2⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h2⟩
    · obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule; exact .inl h1
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine L.quotient_by_root_substitution (cs := rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_01Rule034BinomialPowerSubstitution.body [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))])
      (fun ρ => 0 < ρ "a" + ρ "b" * ρ "x" ^ ρ "n") (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 _ (List.mem_singleton_self _)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2
      read_rule at h2
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase] at hc
      read_rule at hc
      refine ⟨hc.1, fun v hw h1 h2 => ?_⟩
      have hw : 0 < env "a" + env "b" * v ^ env "n" := by simpa using hw
      have hR := isQuotientByRootAt_real (E := E) (m := 0) (p := env "p") hc.1 h1 (show 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, (0 : ℝ) = k from .inr ⟨L.pow.ne_zero _ _ h1, 0, by simp⟩) hw (hc.2.2.1.imp_right fun h => ⟨hc.2.1, by simpa only [one_mul] using h.2⟩)
      refine ⟨hR, ?_⟩
      read_rule
      simp only [one_mul]
      refine ⟨?_, hR.split⟩
      simp only [hc.1, h1, hR.ratio, hR.shifted, L.pow.ne_zero _ _ h2, not_false_eq_true, and_self, or_true, and_true]

theorem rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents_holds_real : rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.quotient_by_root_substitution (cs := rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents.conditions) (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc => ?_
  simp only [rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents] at hc
  read_rule at hc
  refine ⟨hc.1, fun v _ h1 h2 => ?_⟩
  have hR := isQuotientByRootAt_real_of_small_exponent (E := E) (m := 0) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 h1 (show 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, (0 : ℝ) = k from .inr ⟨L.pow.ne_zero _ _ h1, 0, by simp⟩) h2 (s := env "p" + (env "n")⁻¹) (by rw [zero_add, one_mul])
  refine ⟨hR, ?_⟩
  read_rule
  simp only [one_mul]
  refine ⟨?_, hR.split⟩
  simp only [hc.1, h1, hR.ratio, hR.shifted, L.pow.ne_zero _ _ h2, not_false_eq_true, and_self, or_true, and_true]

theorem rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine L.quotient_by_root_substitution (cs := rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_01Rule034BinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_01Rule034BinomialPowerSubstitutionSmallExponents] at hc
      read_rule at hc
      refine ⟨hc.1, fun v hw h1 h2 => ?_⟩
      have hv : v ∈ Complex.slitPlane := by simpa using hw
      have hR := isQuotientByRootAt_complex_of_conditions (E := E) (m := 0) (p := env "p") (s := env "p" + (env "n")⁻¹) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hv
      refine ⟨hR, ?_⟩
      read_rule
      simp only [one_mul]
      refine ⟨?_, hR.split⟩
      simp only [hc.1, h1, hR.ratio, hR.shifted, L.pow.ne_zero _ _ h2, not_false_eq_true, and_self, or_true, and_true]

/-- `a = b = p = 1`, `n = 2`: at `x = 2 i` the base `1 + x^2` is `-3`. -/
def rubi01_01_03_01Rule034BinomialPowerSubstitutionNegativeBaseSample : String → ℂ := fun v => if v = "n" then 2 else 1

/-- Over ℂ at `n = 2`, `a = b = p = 1`, `x = 2 i`: the integrand is `-3`, and `y = x/(1 + x^2)^(1/2)` has no value, because `1 + x^2 = -3` lies on the cut. -/
theorem rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase_not_holds_complex : ¬rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  refine not_substitution_of_negative_base rubi01_01_03_01Rule034BinomialPowerSubstitutionNegativeBaseSample ⟨rfl, rfl, rfl, rfl⟩ (fun k hk => ?_) (fun v _ h1 h2 => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_01Rule034BinomialPowerSubstitutionNegativeBaseSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · exact .inl (complexWithHeads_zero_lt_one _)
    · exact complexWithHeads_zero_lt_one _
  · simp only [rubi01_01_03_01Rule034BinomialPowerSubstitutionPositiveBase, rubi01_01_03_01Rule034BinomialPowerSubstitution]
    read_rule
    simpa [rubi01_01_03_01Rule034BinomialPowerSubstitutionNegativeBaseSample] using And.intro h1 h2

end OSR.Rubi
