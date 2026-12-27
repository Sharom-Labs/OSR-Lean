module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedQuotientByRoot
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.EulerShiftCovers
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.QuotientByRootForEveryExponent
import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.SubstitutionDomain

/-!
# `x^m (a + b x^n)^p` with `y = x/(a + b x^n)^(1/n)` for every exponent

RUBI's rules #69 and #71 substitute this `y` for integers `m`, `n` and a fraction `p`: `∫ x^m (a + b x^n)^p dx = a^s ∫ y^m (1 - b y^n)^(-s - 1) dy` with
`s = p + (m + 1)/n`. #71 writes `a^s` as `(a/(a + b x^n))^s (a + b x^n)^s`. The variants of both rules:

* `PositiveBase`: over ℝ, where `a + b x^n > 0`, for every `n ≠ 0`, `m` and `p`. It is refuted over ℂ;
* `SmallExponents`: over ℂ off the negative real axis, and over ℝ with no point left out, for `a > 0`, `b ≥ 0` and every real `n ≠ 0` from -1 to 1.

RUBI's rules #70 and #72 do the same for `x^m (a₁ + b₁ x^n)^p (a₂ + b₂ x^n)^p` with `a₂ b₁ + a₁ b₂ = 0`. Their corrected forms get `PositiveBase`, too:
over ℝ, where both bases are positive, for every `n ≠ 0`, `m` and `p`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Over ℝ, where `a + b x^n > 0`: every `n ≠ 0`, `m` and `p`, if `a > 0` or `p + (m + 1)/n` is an integer. For an integer `p`, `a` or `b` must be positive. -/
def rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase : CalculusRule := { rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution.id ++ "PositiveBase"
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .or (.gt (.var "a") (.int 0)) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .or (.nint (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)))]
  offCutReal := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  description := "Rubi 4.17.3.0 1.1.3.2 #69: every exponent where the base is positive" }

/-- The heads `rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase` uses, with their registered meanings. -/
def rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase.heads : List HeadSemantics := []

/-- For `a > 0`, `b ≥ 0` and every real `n ≠ 0` from -1 to 1: over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .gt (.var "a") (.int 0),
    .ge (.var "b") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.2 #69: every n from -1 to 1 for a > 0 and b >= 0" }

/-- The heads `rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase_holds_real : rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase, rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution] at hc ht ⊢
    read_rule at hc
    by_cases hp : ∃ k : ℤ, env "p" = k
    swap
    · refine ⟨t, ht.mono fun v h => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨h, fun e he => ?_⟩⟩
      have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
      read_rule at h
      obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule; exact h.2.1
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact Or.resolve_right h.2.2 fun h => hp h.2
    obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos hc.1 (hc.2.2.2.resolve_left (not_not.2 hp))
    refine ⟨s, h.mono fun v ⟨h1, h2⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h1, .inl h2⟩
    · obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule; exact .inl h1
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine L.monomial_quotient_by_root_substitution (cs := rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution.body [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))])
      (fun ρ => 0 < ρ "a" + ρ "b" * ρ "x" ^ ρ "n") (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 _ (List.mem_singleton_self _)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2
      read_rule at h2
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase] at hc
      read_rule at hc
      refine ⟨hc.1, fun v hw h1 h0 h2 => ?_⟩
      have hw : 0 < env "a" + env "b" * v ^ env "n" := by simpa using hw
      have hR := isQuotientByRootAt_real (E := E) (m := (env "m")) (p := env "p") hc.1 h1 (show 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, env "m" = k from h0) hw (hc.2.2.1.imp_right fun h => ⟨hc.2.1, by simpa only [one_mul] using h.2⟩)
      refine ⟨hR, ?_⟩
      read_rule
      simp only [hc.1, hR.coeff, not_false_eq_true, and_self, or_true]

theorem rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents_holds_real : rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.monomial_quotient_by_root_substitution (cs := rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents.conditions) (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc => ?_
  simp only [rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents] at hc
  read_rule at hc
  refine ⟨hc.1, fun v _ h1 h0 h2 => ?_⟩
  have hR := isQuotientByRootAt_real_of_small_exponent (E := E) (m := (env "m")) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 h1 (show 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, env "m" = k from h0) h2 (s := env "p" + (env "m" + 1) * (env "n")⁻¹) rfl
  refine ⟨hR, ?_⟩
  read_rule
  simp only [hc.1, hR.coeff, not_false_eq_true, and_self, or_true]

theorem rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine L.monomial_quotient_by_root_substitution (cs := rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionSmallExponents] at hc
      read_rule at hc
      refine ⟨hc.1, fun v hw h1 h0 h2 => ?_⟩
      have hv : v ∈ Complex.slitPlane := by simpa using hw
      have hR := isQuotientByRootAt_complex_of_conditions (E := E) (m := (env "m")) (p := env "p") (s := env "p" + (env "m" + 1) * (env "n")⁻¹) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hv
      refine ⟨hR, ?_⟩
      read_rule
      simp only [hc.1, hR.coeff, not_false_eq_true, and_self, or_true]

/-- `a = b = p = 1`, `n = 2` and `m = 1`: at `x = 2 i` the base `1 + x^2` is `-3`. -/
def rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionNegativeBaseSample : String → ℂ := fun v => if v = "n" then 2 else 1

/-- Over ℂ at `n = 2`, `a = b = p = 1`, `m = 1`, `x = 2 i`: the integrand is `-6 i`, and `y = x/(1 + x^2)^(1/2)` has no value, because `1 + x^2 = -3` lies on the cut. -/
theorem rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase_not_holds_off_all_cuts : ¬rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase.heads .complex := fun h => by
  refine not_substitution_of_negative_base rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionNegativeBaseSample ⟨rfl, rfl, rfl, rfl⟩ (fun k hk => ?_) (fun v h0 h1 h2 => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionNegativeBaseSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · exact .inl (complexWithHeads_zero_lt_one _)
    · exact complexWithHeads_zero_lt_one _
  · simp only [rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase, rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution]
    read_rule
    simpa [rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionNegativeBaseSample] using And.intro h0 (And.intro h1 h2)

/-- The substituted variable still requires a fractional power of the varying base `1 + x² = -3` at `x = 2i`. -/
theorem rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase_not_holds_complex : ¬rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env := rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionNegativeBaseSample
  have L := InterpretationLaws.complexWithHeads E
  have e : (1 : ℂ) + (2 * Complex.I) ^ 2 = -3 := by rw [mul_pow, Complex.I_sq]; norm_num
  have hc : ∀ c ∈ rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c := by
    intro k hk
    simp only [rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [env, rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionNegativeBaseSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · exact .inl (complexWithHeads_zero_lt_one _)
    · exact complexWithHeads_zero_lt_one _
  have hK : rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase.ConstantsAreOffCuts E env := by
    constants_off_cuts [rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase, rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution, env, rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionNegativeBaseSample]
  have hF : ∀ v : ℂ, (PowerExtension.complexWithHeads E).powDefined v 1 →
      (PowerExtension.complexWithHeads E).powDefined v 2 →
      (PowerExtension.complexWithHeads E).powDefined (1 + (PowerExtension.complexWithHeads E).pow v 2) 1 →
      TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase.body := by
    intro v h0 h1 h2
    simp only [rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionPositiveBase, rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitution]
    read_rule
    simpa [env, rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionNegativeBaseSample] using And.intro h0 (And.intro h1 h2)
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
    simp only [env, rubi01_01_03_02Rule069XPowerTimesBinomialPowerSubstitutionNegativeBaseSample, one_mul, String.reduceEq, ite_true, ite_false] at h
    have e2 : (1 : ℂ) + (PowerExtension.complexWithHeads E).pow (2 * Complex.I) 2 = -3 := by
      change (1 : ℂ) + (2 * Complex.I) ^ (2 : ℂ) = -3
      rw [← e]; norm_cast
    rw [e2] at h
    have h3 : ¬(PowerExtension.complexWithHeads E).powDefined (-3) (2 : ℂ)⁻¹ := fun h => by
      rcases h with h | ⟨-, k, hk⟩
      · rcases h with h | h <;> norm_num at h
      · exact two_inv_ne_int k hk
    exact h.1.2.2.elim (fun h => absurd h.1 (by decide)) h3


/-- Over ℝ, where `a + b x^n > 0`: every `n ≠ 0`, `m` and `p`, if `a > 0` or `p + (m + 1)/n` is an integer. For an integer `p`, `a` or `b` must be positive. -/
def rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase : CalculusRule := { rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution.id ++ "PositiveBase"
  conditions := [.ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .or (.gt (.var "a") (.int 0)) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))))),
    .or (.nint (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)))]
  offCutReal := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
  description := "Rubi 4.17.3.0 1.1.3.2 #71: every exponent where the base is positive" }

/-- The heads `rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase` uses, with their registered meanings. -/
def rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase.heads : List HeadSemantics := []

/-- For `a > 0`, `b ≥ 0` and every real `n ≠ 0` from -1 to 1: over ℂ off the negative real axis, over ℝ with no point left out. -/
def rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents : CalculusRule := { rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution with
  id := rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution.id ++ "SmallExponents"
  conditions := [.ne (.var "n") (.int 0),
    .gt (.var "a") (.int 0),
    .ge (.var "b") (.int 0),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.2 #71: every n from -1 to 1 for a > 0 and b >= 0" }

/-- The heads `rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents` uses, with their registered meanings. -/
def rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase_holds_real : rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase, rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution] at hc ht ⊢
    read_rule at hc
    by_cases hp : ∃ k : ℤ, env "p" = k
    swap
    · refine ⟨t, ht.mono fun v h => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨h, fun e he => ?_⟩⟩
      have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
      read_rule at h
      obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule; exact h.2.1
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact Or.resolve_right h.2.2 fun h => hp h.2
    obtain ⟨s, -, h⟩ := exists_pos_of_real_binomial_pos hc.1 (hc.2.2.2.resolve_left (not_not.2 hp))
    refine ⟨s, h.mono fun v ⟨h1, h2⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨.inl h1, .inl h1, .inl h2⟩
    · obtain rfl := List.mem_singleton.1 he
      refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
      · read_rule; exact .inl h1
      · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
  · have L := InterpretationLaws.realWithHeads E
    refine L.monomial_quotient_by_root_substitution (cs := rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution.body [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))])
      (fun ρ => 0 < ρ "a" + ρ "b" * ρ "x" ^ ρ "n") (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 _ (List.mem_singleton_self _)).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2
      read_rule at h2
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase] at hc
      read_rule at hc
      refine ⟨hc.1, fun v hw h1 h0 h2 => ?_⟩
      have hw : 0 < env "a" + env "b" * v ^ env "n" := by simpa using hw
      have hR := isQuotientByRootAt_real (E := E) (m := (env "m")) (p := env "p") hc.1 h1 (show 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, env "m" = k from h0) hw (hc.2.2.1.imp_right fun h => ⟨hc.2.1, by simpa only [one_mul] using h.2⟩)
      refine ⟨hR, ?_⟩
      read_rule
      refine ⟨?_, hR.split⟩
      simp only [hc.1, h1, hR.ratio, hR.shifted, L.pow.ne_zero _ _ h2, not_false_eq_true, and_self, or_true, and_true]

theorem rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents_holds_real : rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.monomial_quotient_by_root_substitution (cs := rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents.conditions) (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc => ?_
  simp only [rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents] at hc
  read_rule at hc
  refine ⟨hc.1, fun v _ h1 h0 h2 => ?_⟩
  have hR := isQuotientByRootAt_real_of_small_exponent (E := E) (m := (env "m")) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 h1 (show 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, env "m" = k from h0) h2 (s := env "p" + (env "m" + 1) * (env "n")⁻¹) rfl
  refine ⟨hR, ?_⟩
  read_rule
  refine ⟨?_, hR.split⟩
  simp only [hc.1, h1, hR.ratio, hR.shifted, L.pow.ne_zero _ _ h2, not_false_eq_true, and_self, or_true, and_true]

theorem rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents_holds_complex : rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents.heads], fun E _ => ⟨?_, ?_⟩⟩
  · refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun v => trivial, HasNonzeroDerivativeNear.var t⟩
  · have L := InterpretationLaws.complexWithHeads E
    refine L.monomial_quotient_by_root_substitution (cs := rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution.body [.var "x"])
      (fun ρ => ρ "x" ∈ Complex.slitPlane) (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, (h1.2 _ (List.mem_singleton_self _)).2⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionSmallExponents] at hc
      read_rule at hc
      refine ⟨hc.1, fun v hw h1 h0 h2 => ?_⟩
      have hv : v ∈ Complex.slitPlane := by simpa using hw
      have hR := isQuotientByRootAt_complex_of_conditions (E := E) (m := (env "m")) (p := env "p") (s := env "p" + (env "m" + 1) * (env "n")⁻¹) hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2 hv
      refine ⟨hR, ?_⟩
      read_rule
      refine ⟨?_, hR.split⟩
      simp only [hc.1, h1, hR.ratio, hR.shifted, L.pow.ne_zero _ _ h2, not_false_eq_true, and_self, or_true, and_true]

/-- `a = b = p = 1`, `n = 2` and `m = 1`: at `x = 2 i` the base `1 + x^2` is `-3`. -/
def rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionNegativeBaseSample : String → ℂ := fun v => if v = "n" then 2 else 1

/-- Over ℂ at `n = 2`, `a = b = p = 1`, `m = 1`, `x = 2 i`: the integrand is `-6 i`, and `y = x/(1 + x^2)^(1/2)` has no value, because `1 + x^2 = -3` lies on the cut. -/
theorem rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase_not_holds_complex : ¬rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  refine not_substitution_of_negative_base rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionNegativeBaseSample ⟨rfl, rfl, rfl, rfl⟩ (fun k hk => ?_) (fun v h0 h1 h2 => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionNegativeBaseSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · exact .inl (complexWithHeads_zero_lt_one _)
    · exact complexWithHeads_zero_lt_one _
  · simp only [rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionPositiveBase, rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitution]
    read_rule
    simpa [rubi01_01_03_02Rule071XPowerTimesBinomialPowerSubstitutionNegativeBaseSample] using And.intro h0 (And.intro h1 h2)

/-- Over ℝ, where `a₁ + b₁ x^n > 0` and `a₂ + b₂ x^n > 0`: every `n ≠ 0`, `m` and `p`. If `p + (m + 1)/(2 n)` is no integer, `a₁` and `a₂` are positive. -/
def rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase : CalculusRule := { rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected with
  id := rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.id ++ "PositiveBase"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "a2") (.int 0),
    .or (.gt (.var "a1") (.int 0)) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))),
    .or (.gt (.var "a2") (.int 0)) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))),
    .or (.nint (.var "p")) (.or (.gt (.var "a1") (.int 0)) (.gt (.var "b1") (.int 0))),
    .or (.nint (.var "p")) (.or (.gt (.var "a2") (.int 0)) (.gt (.var "b2") (.int 0)))]
  offCutReal := [(.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))),
    (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n"))))]
  description := "Rubi 4.17.3.0 1.1.3.2 #70, corrected: every exponent where both bases are positive" }

/-- The heads `rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase` uses, with their registered meanings. -/
def rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase_holds_real : rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected] at hc ht ⊢
    read_rule at hc
    by_cases hp : ∃ k : ℤ, env "p" = k
    swap
    · refine ⟨t, ht.mono fun v h => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨h, fun e he => ?_⟩⟩
      have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
      read_rule at h
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact h.2.1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact Or.resolve_right h.1.2.2 fun h => hp h.2
      · obtain rfl := List.mem_singleton.1 he
        refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact h.2.1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact Or.resolve_right h.2.2 fun h => hp h.2
    obtain ⟨s, -, h⟩ := exists_pos_of_two_real_binomials_pos hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 (hc.2.2.2.2.2.2.1.resolve_left (not_not.2 hp)) (hc.2.2.2.2.2.2.2.resolve_left (not_not.2 hp))
    refine ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h1, .inl h2⟩, .inl h1, .inl h3⟩
    · rcases List.mem_cons.1 he with rfl | he
      · refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact .inl h1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
      · obtain rfl := List.mem_singleton.1 he
        refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact .inl h1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h3
  · have L := InterpretationLaws.realWithHeads E
    refine L.monomial_quotient_by_root_pair_substitution (cs := rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.body rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.offCutReal)
      (fun ρ => 0 < ρ "a1" + ρ "b1" * ρ "x" ^ ρ "n" ∧ 0 < ρ "a2" + ρ "b2" * ρ "x" ^ ρ "n") (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (by simp [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase])).2
      have h3 := (h1.2 (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (by simp [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase])).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2 h3
      read_rule at h2 h3
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, h3⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase] at hc
      read_rule at hc
      refine ⟨hc.2.1, fun v hw h1 h0 => ?_⟩
      have hw : 0 < env "a1" + env "b1" * v ^ env "n" ∧ 0 < env "a2" + env "b2" * v ^ env "n" := by simpa using hw
      have ha₁ : 0 < env "a1" ∨ env "a1" ≠ 0 ∧ ∃ k : ℤ, env "p" + (env "m" + 1) * (2 * env "n")⁻¹ = k := hc.2.2.2.2.1.imp_right fun h => ⟨hc.2.2.1, h.2⟩
      have ha₂ : 0 < env "a2" ∨ env "a2" ≠ 0 ∧ ∃ k : ℤ, env "p" + (env "m" + 1) * (2 * env "n")⁻¹ = k := hc.2.2.2.2.2.1.imp_right fun h => ⟨hc.2.2.2.1, h.2⟩
      have hR := isQuotientByRootPairAt_real (E := E) (m := env "m") (p := env "p") hc.1 hc.2.1 h1 h0 hw.1 hw.2 ha₁ ha₂
      refine ⟨hR, ?_⟩
      read_rule
      simp only [mul_ne_zero two_ne_zero hc.2.1, hR.quotient.coeff, not_false_eq_true, and_self, or_true]

/-- `a₁ = b₁ = a₂ = m = p = 1`, `b₂ = -1` and `n = 2`: at `x = 2 i` the base `1 + x^2` is `-3`. -/
def rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedNegativeBaseSample : String → ℂ := fun v => if v = "n" then 2 else if v = "b2" then -1 else 1

/-- Over ℂ at `n = 2`, `a₁ = b₁ = a₂ = m = p = 1`, `b₂ = -1`, `x = 2 i`: the integrand is `-30 i`, and `y = x/((1 + x^2)^(1/4) (1 - x^2)^(1/4))` has no value, because `1 + x^2 = -3` lies on the cut. -/
theorem rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase_not_holds_off_all_cuts : ¬rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.HoldsOffAllCutsWithHeads rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.heads .complex := fun h => by
  refine not_substitution_of_negative_base_pair rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedNegativeBaseSample ⟨rfl, rfl, rfl⟩ (fun k hk => ?_) (fun v h0 h1 h2 h3 => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedNegativeBaseSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · exact .inl (complexWithHeads_zero_lt_one _)
    · exact .inl (complexWithHeads_zero_lt_one _)
    · exact complexWithHeads_zero_lt_one _
    · exact .inl (complexWithHeads_zero_lt_one _)
  · simp only [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected]
    read_rule
    simpa [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedNegativeBaseSample] using And.intro (And.intro h0 (And.intro h1 h2)) (And.intro h1 h3)

/-- The substituted variable still requires a fractional power of the varying base `1 + x² = -3` at `x = 2i`. -/
theorem rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase_not_holds_complex : ¬rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env := rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedNegativeBaseSample
  have L := InterpretationLaws.complexWithHeads E
  have e0 : (2 * Complex.I) ^ 2 = -4 := by rw [mul_pow, Complex.I_sq]; norm_num
  have e : (1 : ℂ) + (2 * Complex.I) ^ 2 = -3 := by rw [e0]; norm_num
  have hc : ∀ c ∈ rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c := by
    intro k hk
    simp only [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [env, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedNegativeBaseSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · exact .inl (complexWithHeads_zero_lt_one _)
    · exact .inl (complexWithHeads_zero_lt_one _)
    · exact complexWithHeads_zero_lt_one _
    · exact .inl (complexWithHeads_zero_lt_one _)
  have hK : rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.ConstantsAreOffCuts E env := by
    constants_off_cuts [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected, env, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedNegativeBaseSample]
  have hF : ∀ v : ℂ, (PowerExtension.complexWithHeads E).powDefined v 1 →
      (PowerExtension.complexWithHeads E).powDefined v 2 →
      (PowerExtension.complexWithHeads E).powDefined (1 + (PowerExtension.complexWithHeads E).pow v 2) 1 →
      (PowerExtension.complexWithHeads E).powDefined (1 + -(PowerExtension.complexWithHeads E).pow v 2) 1 →
      TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.body := by
    intro v h0 h1 h2 h3
    simp only [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected]
    read_rule
    simpa [env, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedNegativeBaseSample] using And.intro (And.intro h0 (And.intro h1 h2)) (And.intro h1 h3)
  refine new_variable_defined_at (x := "x") (g := quotientByRootPair) h ⟨rfl, rfl, rfl⟩ rfl rfl hE rfl env hK (2 * Complex.I) hc ?_ ?_
  · have k1 : ContinuousAt (fun v : ℂ => 1 + v ^ 2) (2 * Complex.I) := by fun_prop
    have k2 : ContinuousAt (fun v : ℂ => 1 + -v ^ 2) (2 * Complex.I) := by fun_prop
    filter_upwards [isOpen_ne.mem_nhds (show 2 * Complex.I ≠ 0 by simp), k1.eventually_ne (show (1 : ℂ) + (2 * Complex.I) ^ 2 ≠ 0 by rw [e]; norm_num),
      k2.eventually_ne (show (1 : ℂ) + -(2 * Complex.I) ^ 2 ≠ 0 by rw [e0]; norm_num)] with v h1 h2 h3
    refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (hF v (.inr ⟨h1, 1, by simp⟩) (.inr ⟨h1, 2, by simp⟩) (.inr ⟨?_, 1, by simp⟩) (.inr ⟨?_, 1, by simp⟩))
    · change (1 : ℂ) + v ^ (2 : ℂ) ≠ 0
      exact_mod_cast h2
    · change (1 : ℂ) + -v ^ (2 : ℂ) ≠ 0
      exact_mod_cast h3
  · intro hg
    have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hg
    simp only [quotientByRootPair, firstBinomialInX, secondBinomialInX, halfInverse] at h
    read_rule at h
    simp only [env, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedNegativeBaseSample, one_mul, String.reduceEq, ite_true, ite_false] at h
    have e2 : (1 : ℂ) + (PowerExtension.complexWithHeads E).pow (2 * Complex.I) 2 = -3 := by
      change (1 : ℂ) + (2 * Complex.I) ^ (2 : ℂ) = -3
      rw [← e]; norm_cast
    rw [e2] at h
    have h3 : ¬(PowerExtension.complexWithHeads E).powDefined (-3) (2 * 2 : ℂ)⁻¹ := fun h => by
      rcases h with h | ⟨-, k, hk⟩
      · rcases h with h | h <;> norm_num at h
      · exact two_inv_ne_int (2 * k) (by push_cast; rw [← hk]; norm_num)
    exact h.1.1.2.2.elim (fun h => absurd h.1 (by decide)) h3


/-- Over ℝ, where `a₁ + b₁ x^n > 0` and `a₂ + b₂ x^n > 0`: every `n ≠ 0`, `m` and `p`. If `p + (m + 1)/(2 n)` is no integer, `a₁` and `a₂` are positive. -/
def rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase : CalculusRule := { rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected with
  id := rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.id ++ "PositiveBase"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "a2") (.int 0),
    .or (.gt (.var "a1") (.int 0)) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))),
    .or (.gt (.var "a2") (.int 0)) (.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1)))))),
    .or (.nint (.var "p")) (.or (.gt (.var "a1") (.int 0)) (.gt (.var "b1") (.int 0))),
    .or (.nint (.var "p")) (.or (.gt (.var "a2") (.int 0)) (.gt (.var "b2") (.int 0)))]
  offCutReal := [(.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))),
    (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n"))))]
  description := "Rubi 4.17.3.0 1.1.3.2 #72, corrected: every exponent where both bases are positive" }

/-- The heads `rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase` uses, with their registered meanings. -/
def rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase_holds_real : rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_substitution_covers ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.heads]) (fun E env hc ⟨t, ht⟩ => ?_) fun E => ?_
  · have L := InterpretationLaws.realWithHeads E
    have hc := L.allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected] at hc ht ⊢
    read_rule at hc
    by_cases hp : ∃ k : ℤ, env "p" = k
    swap
    · refine ⟨t, ht.mono fun v h => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨h, fun e he => ?_⟩⟩
      have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
      read_rule at h
      rcases List.mem_cons.1 he with rfl | he
      · refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact h.2.1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact Or.resolve_right h.1.2.2 fun h => hp h.2
      · obtain rfl := List.mem_singleton.1 he
        refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact h.2.1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact Or.resolve_right h.2.2 fun h => hp h.2
    obtain ⟨s, -, h⟩ := exists_pos_of_two_real_binomials_pos hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 (hc.2.2.2.2.2.2.1.resolve_left (not_not.2 hp)) (hc.2.2.2.2.2.2.2.resolve_left (not_not.2 hp))
    refine ⟨s, h.mono fun v ⟨h1, h2, h3⟩ => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, fun e he => ?_⟩⟩
    · refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      read_rule
      exact ⟨⟨.inl h1, .inl h1, .inl h2⟩, .inl h1, .inl h3⟩
    · rcases List.mem_cons.1 he with rfl | he
      · refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact .inl h1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h2
      · obtain rfl := List.mem_singleton.1 he
        refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
        · read_rule; exact .inl h1
        · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]; read_rule; exact h3
  · have L := InterpretationLaws.realWithHeads E
    refine L.monomial_quotient_by_root_pair_substitution (cs := rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.conditions) (F' := undefinedOnBranchCutsOf rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.body rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.offCutReal)
      (fun ρ => 0 < ρ "a1" + ρ "b1" * ρ "x" ^ ρ "n" ∧ 0 < ρ "a2" + ρ "b2" * ρ "x" ^ ρ "n") (by decide) (fun ρ h => ?_) (fun ρ => ?_) fun env hc => ?_
    · have h1 := (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h
      have h2 := (h1.2 (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (by simp [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase])).2
      have h3 := (h1.2 (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (by simp [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase])).2
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h2 h3
      read_rule at h2 h3
      exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h1.1, h2, h3⟩
    · rw [evalWithPowers_undefinedOnBranchCutsOf]; exact (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1
    · simp only [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase] at hc
      read_rule at hc
      refine ⟨hc.2.1, fun v hw h1 h0 => ?_⟩
      have hw : 0 < env "a1" + env "b1" * v ^ env "n" ∧ 0 < env "a2" + env "b2" * v ^ env "n" := by simpa using hw
      have ha₁ : 0 < env "a1" ∨ env "a1" ≠ 0 ∧ ∃ k : ℤ, env "p" + (env "m" + 1) * (2 * env "n")⁻¹ = k := hc.2.2.2.2.1.imp_right fun h => ⟨hc.2.2.1, h.2⟩
      have ha₂ : 0 < env "a2" ∨ env "a2" ≠ 0 ∧ ∃ k : ℤ, env "p" + (env "m" + 1) * (2 * env "n")⁻¹ = k := hc.2.2.2.2.2.1.imp_right fun h => ⟨hc.2.2.2.1, h.2⟩
      have hR := isQuotientByRootPairAt_real (E := E) (m := env "m") (p := env "p") hc.1 hc.2.1 h1 h0 hw.1 hw.2 ha₁ ha₂
      have g1 := div_rpow_mul_rpow_of_pos (s := env "p" + (env "m" + 1) * (2 * env "n")⁻¹) hw.1 ha₁
      have g2 := div_rpow_mul_rpow_of_pos (s := env "p" + (env "m" + 1) * (2 * env "n")⁻¹) hw.2 ha₂
      refine ⟨hR, ?_⟩
      read_rule
      refine ⟨?_, ?_⟩
      · have d1 : (PowerExtension.realWithHeads E).powDefined (env "a1" * (env "a1" + env "b1" * (PowerExtension.realWithHeads E).pow v (env "n"))⁻¹) (env "p" + (env "m" + 1) * (2 * env "n")⁻¹) := g1.1
        have d2 : (PowerExtension.realWithHeads E).powDefined (env "a2" * (env "a2" + env "b2" * (PowerExtension.realWithHeads E).pow v (env "n"))⁻¹) (env "p" + (env "m" + 1) * (2 * env "n")⁻¹) := g2.1
        have d3 : (PowerExtension.realWithHeads E).powDefined (env "a1" + env "b1" * (PowerExtension.realWithHeads E).pow v (env "n")) (env "p" + (env "m" + 1) * (2 * env "n")⁻¹) := .inl hw.1
        have d4 : (PowerExtension.realWithHeads E).powDefined (env "a2" + env "b2" * (PowerExtension.realWithHeads E).pow v (env "n")) (env "p" + (env "m" + 1) * (2 * env "n")⁻¹) := .inl hw.2
        simp only [mul_ne_zero two_ne_zero hc.2.1, h1, d1, d2, d3, d4, L.pow.ne_zero _ _ d3, L.pow.ne_zero _ _ d4, not_false_eq_true, and_self, or_true]
      · have e3 := rpow_mul_rpow_of_pos_or_int ha₁ ha₂
        rw [← g1.2, ← g2.2] at e3
        exact (mul_assoc _ _ _).trans e3

/-- `a₁ = b₁ = a₂ = m = p = 1`, `b₂ = -1` and `n = 2`: at `x = 2 i` the base `1 + x^2` is `-3`. -/
def rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedNegativeBaseSample : String → ℂ := fun v => if v = "n" then 2 else if v = "b2" then -1 else 1

/-- Over ℂ at `n = 2`, `a₁ = b₁ = a₂ = m = p = 1`, `b₂ = -1`, `x = 2 i`: the integrand is `-30 i`, and `y = x/((1 + x^2)^(1/4) (1 - x^2)^(1/4))` has no value, because `1 + x^2 = -3` lies on the cut. -/
theorem rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase_not_holds_complex : ¬rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| fun h => by
  refine not_substitution_of_negative_base_pair rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedNegativeBaseSample ⟨rfl, rfl, rfl⟩ (fun k hk => ?_) (fun v h0 h1 h2 h3 => ?_) (substitutionHolds_of_nil_complex ⟨rfl, rfl, rfl⟩ h)
  · simp only [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedNegativeBaseSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
    · exact .inl (complexWithHeads_zero_lt_one _)
    · exact .inl (complexWithHeads_zero_lt_one _)
    · exact complexWithHeads_zero_lt_one _
    · exact .inl (complexWithHeads_zero_lt_one _)
  · simp only [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedPositiveBase, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected]
    read_rule
    simpa [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedNegativeBaseSample] using And.intro (And.intro h0 (And.intro h1 h2)) (And.intro h1 h3)

end OSR.Rubi
